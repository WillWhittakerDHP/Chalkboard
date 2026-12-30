"""Exercise workspace Git recovery against a disposable local origin (no server or credentials)."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C


def shell_git(*args, cwd):
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def refused(call, phrase):
    try:
        call()
    except C.Forbidden as exc:
        assert phrase in str(exc), str(exc)
    else:
        raise AssertionError(f"expected refusal containing {phrase!r}")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    C.STATE, C.WS_ROOT = root / "gateway", root / "workspaces"
    ws, branch = "continuity", "lab/continuity"
    repo = C.WS_ROOT / ws / "repo"
    origin, author = root / "origin.git", root / "author"
    for directory in (C.ws_gitdir(ws).parent, C.ws_meta_path(ws).parent, repo.parent):
        directory.mkdir(parents=True)
    shell_git("init", "--bare", "--initial-branch=main", str(origin), cwd=root)
    shell_git("clone", str(origin), str(author), cwd=root)
    shell_git("config", "user.name", "Fixture", cwd=author)
    shell_git("config", "user.email", "fixture@example.invalid", cwd=author)

    def change(path, contents):
        (author / path).write_text(contents)
        shell_git("add", "-f", path, cwd=author)
        shell_git("commit", "-m", f"change {path}", cwd=author)
        shell_git("push", "origin", f"HEAD:refs/heads/{branch}", cwd=author)
        return shell_git("rev-parse", "HEAD", cwd=author)

    (author / ".gitignore").write_text("generated.txt\n")
    shell_git("add", ".gitignore", cwd=author)
    first = change("Proof.lean", "theorem original : True := trivial\n")
    shell_git("push", "origin", "HEAD:refs/heads/main", cwd=author)
    C.MIRROR = root / "mirror.git"
    shell_git("clone", "--mirror", str(origin), str(C.MIRROR), cwd=root)
    shell_git("clone", "--separate-git-dir", str(C.ws_gitdir(ws)), "-b", branch, str(origin), str(repo), cwd=root)
    C.REPO_URL = str(origin.with_suffix(""))
    m = {"ws": ws, "branch": branch, "base": "main", "head_at_creation": first, "build_id": "fixture",
         "commission": "CE-01", "created_by_participant": "formalizer"}
    C.atomic_json(C.ws_meta_path(ws), m)
    who = C.Principal("t", "fixture", ["lean"])
    own = {"role": "specialist", "commission": "CE-01", "participant_id": "formalizer"}
    other = dict(own, participant_id="other")
    git = C.git

    def local_git(workspace, *args, **kwargs):
        if args[0] == "fetch":       # Only the test fetches from a local file fixture.
            args = ("-c", "protocol.file.allow=always", *args)
        return git(workspace, *args, **kwargs)

    def status():
        return C.workspace_status(who, ws)

    def sync():
        return C.sync_from_remote(who, ws)

    def publish(*, push=True):
        return C.publish(who, ws, push=push, bound=own)

    with patch.object(C, "git", local_git):
        s = status()
        assert s["base"] == "main" and s["build_id"] == "fixture" and s["repository"] == C.REPO_URL, s
        assert s["head_at_creation"] == s["head"] == s["last_known_upstream"] == first and not s["dirty"], s
        refused(lambda: C.workspace_status(C.Principal("u", "fixture", ["source"]), ws), "lean")
        current = sync()
        assert current["merged"], current
        assert "push" not in publish(), "a clean synchronized checkout has nothing to publish"

        second = change("Proof.lean", "theorem upstream : True := trivial\n")
        assert status()["last_known_upstream"] == first, "status must never fetch"
        (repo / "draft.txt").write_text("unpublished edits")
        assert status()["dirty"] and not sync()["merged"] and status()["head"] == first
        (repo / "draft.txt").unlink()

        # A failed fetch must never merge even an otherwise usable cached upstream commit.
        local_git(ws, "fetch", "origin", f"+refs/heads/{branch}:{C.upstream_ref(branch)}")
        git(ws, "remote", "set-url", "origin", str(root / "missing.git"))
        failed = sync()
        assert not failed["merged"] and "could not be fetched" in failed["why"], failed
        assert "missing.git" in failed["detail"], failed
        assert status()["head"] == first and status()["last_known_upstream"] == second
        git(ws, "remote", "set-url", "origin", str(origin))
        synced = sync()
        assert synced["merged"] and synced["head"] == synced["upstream"] == second, synced

        # An upstream tracked file must not overwrite a local ignored file.
        third = change("generated.txt", "generated upstream")
        (repo / "generated.txt").write_text("private local output")
        assert not status()["dirty"]
        blocked = sync()
        assert not blocked["merged"] and blocked["head"] == second and blocked["upstream"] == third, blocked
        assert (repo / "generated.txt").read_text() == "private local output"
        (repo / "generated.txt").unlink()
        assert sync()["head"] == third

        # A branch longer than one fetch reaches is fetched back to the commit of main it stands on, whether it grew
        # between two synchronizations or over several.
        def grow(count):
            for n in range(count):
                (author / "Long.lean").write_text(f"theorem long_{n} : True := trivial\n")
                shell_git("add", "Long.lean", cwd=author)
                shell_git("commit", "-q", "-m", f"long {n}", cwd=author)
            return change("Long.lean", f"theorem long_last_{count} : True := trivial\n")
        for count in (30, 30, 60):
            third = grow(count)
            assert sync()["head"] == third, count
            assert C.main_base(ws, "HEAD") == first, "what the branch wrote is told from the main it stands on"
            assert "Long.lean" in git(ws, "diff", "--name-only", first).split()

        # A branch that merged a later main since: main is in sight within fifty commits, the commit the workspace is at
        # is not, and the fetch goes back until it is, so that the workspace still fast-forwards.
        grow(60)
        later = shell_git("commit-tree", first + "^{tree}", "-p", first, "-m", "main moves", cwd=author)
        shell_git("push", "origin", f"{later}:refs/heads/main", cwd=author)
        shell_git("--git-dir", str(C.MIRROR), "fetch", "-q", str(origin), "+refs/heads/*:refs/heads/*", cwd=root)
        shell_git("merge", "-q", "--no-ff", "-m", "merge main", later, cwd=author)
        shell_git("push", "origin", f"HEAD:refs/heads/{branch}", cwd=author)
        third = shell_git("rev-parse", "HEAD", cwd=author)
        merged = sync()
        assert merged["merged"] and merged["head"] == third, merged
        assert C.main_base(ws, "HEAD") == later
        # Past the last bounded depth the whole history is fetched: there is no length at which the base is lost.
        with patch.object(C, "DEPTHS", (2, 3, 2147483647)):
            third = grow(12)
            assert sync()["head"] == third and C.main_base(ws, "HEAD") == later
        # A branch that stands on no commit of main this server has is not merged, and nothing is said of what it wrote:
        # the commit a workspace was made at is no evidence of where main is.
        from cascade_gateway import named
        assert "Long.lean" in named._workspace(ws)["files"]
        ahead = grow(1)
        with patch.object(C, "on_main", return_value={"0" * 40}):
            lost = sync()
            assert not lost["merged"] and "no commit of main" in lost["why"] and lost["head"] == third, lost
            try:
                named._workspace(ws)
            except C.GatewayError as exc:
                assert "no commit of main" in str(exc), exc
            else:
                raise AssertionError("what the workspace wrote was told without a base")
        third = ahead
        assert sync()["head"] == third

        # A line of work begun from a later main and merged in: within fifty commits the workspace's own commit and the
        # earlier main are in sight, the later main lies just beyond the other parent. The base is the later main, and
        # what main wrote there is not the workspace's; so for a synchronization, and for a store made anew.
        for side in (49, 60):
            was = shell_git("rev-parse", "--abbrev-ref", "HEAD", cwd=author)
            shell_git("checkout", "-q", "-b", f"mainline{side}", C.main_base(ws, "HEAD"), cwd=author)
            (author / f"Main{side}.lean").write_text("theorem of_main : True := trivial\n")
            shell_git("add", f"Main{side}.lean", cwd=author)
            shell_git("commit", "-q", "-m", "main adds a file", cwd=author)
            newer = shell_git("rev-parse", "HEAD", cwd=author)
            shell_git("push", "origin", f"{newer}:refs/heads/main", cwd=author)
            shell_git("--git-dir", str(C.MIRROR), "fetch", "-q", str(origin), "+refs/heads/*:refs/heads/*", cwd=root)
            for k in range(side):
                (author / f"Side{side}.lean").write_text(f"theorem side_{k} : True := trivial\n")
                shell_git("add", f"Side{side}.lean", cwd=author)
                shell_git("commit", "-q", "-m", f"side {k}", cwd=author)
            shell_git("checkout", "-q", was, cwd=author)
            shell_git("merge", "-q", "--no-ff", "-m", "merge the side line", f"mainline{side}", cwd=author)
            shell_git("push", "origin", f"HEAD:refs/heads/{branch}", cwd=author)
            third = shell_git("rev-parse", "HEAD", cwd=author)
            assert sync()["head"] == third, side
            assert C.main_base(ws, "HEAD") == newer, (side, "the later main is the base")
            wrote = named._workspace(ws)["files"]
            assert f"Side{side}.lean" in wrote and "Long.lean" in wrote and f"Main{side}.lean" not in wrote, (side, wrote)
            anew = root / f"anew{side}.git"
            shell_git("init", "-q", "--bare", str(anew), cwd=root)
            shell_git("--git-dir", str(anew), "remote", "add", "origin", str(origin), cwd=root)
            assert C.fetch_own("anew", branch, "--no-tags", bare_dir=anew) == third
            assert C.main_base("anew", third, bare_dir=anew) == newer, (side, "and for a store made anew")
        # Where the server has no copy of main, what a workspace wrote is not told from the commit it was made at.
        with patch.object(C, "on_main", return_value=set()):
            try:
                named._workspace(ws)
            except C.GatewayError as exc:
                assert "no copy of main" in str(exc), exc
            else:
                raise AssertionError("what the workspace wrote was told without any main")

        # A failed push must leave the exact commit available to retry without creating a new one.
        (repo / "Local.lean").write_text("theorem unpublished : True := trivial\n")
        failed = publish()
        head = failed["commit"]
        assert failed["committed"] and not failed["push"]["pushed"], failed
        s = status()
        assert s["head"] == head and s["last_known_upstream"] == third and not s["dirty"], s
        ahead = sync()
        assert not ahead["merged"] and "local commits ahead" in ahead["why"] and ahead["head"] == head, ahead
        refused(lambda: C.publish(who, ws, bound=other), "only a workspace it created")
        assert "push" not in publish(push=False)
        (C.STATE / "secrets").mkdir()
        (C.STATE / "secrets/github-deploy-key").touch()  # Local Git does not use the placeholder key.
        retry = publish()
        assert not retry["committed"] and retry["push"]["pushed"] and retry["commit"] == head, retry
        assert shell_git("--git-dir", str(origin), "rev-parse", branch, cwd=root) == head
        receipt = json.loads((C.STATE / "published" / (head + ".json")).read_text())
        assert receipt == {"workspace": ws, "commit": head, "commission": "CE-01"}, receipt
        assert status()["last_known_upstream"] == head

        # A local-only checkpoint can be published with the same operation.
        (repo / "Local.lean").write_text("theorem checkpointed : True := trivial\n")
        local = publish(push=False)
        assert local["committed"] and "push" not in local, local
        run = subprocess.run

        def push_times_out(argv, **kw):
            if "push" in argv:
                raise subprocess.TimeoutExpired("git push", 300)
            return run(argv, **kw)
        with patch.object(C.subprocess, "run", push_times_out):
            timeout = C.push_branch(ws, branch, local["commit"])
        assert not timeout["pushed"] and "outcome unknown" in timeout["why"], timeout
        sent = publish()
        assert not sent["committed"] and sent["push"]["pushed"] and sent["commit"] == local["commit"], sent

        # Divergence never rewrites local or remote history.
        (repo / "Local.lean").write_text("theorem divergent : True := trivial\n")
        checkpoint = publish(push=False)
        shell_git("pull", "--ff-only", "origin", branch, cwd=author)
        remote = change("Remote.lean", "theorem another : True := trivial\n")
        divergent = sync()
        assert not divergent["merged"] and "fast-forward" in divergent["detail"], divergent
        assert divergent["head"] == checkpoint["commit"] and divergent["upstream"] == remote, divergent
        rejected = publish()
        assert not rejected["committed"] and not rejected["push"]["pushed"], rejected
        assert status()["head"] == checkpoint["commit"] and status()["last_known_upstream"] == remote
        assert shell_git("--git-dir", str(origin), "rev-parse", branch, cwd=root) == remote

        # A workspace on a new remote branch can publish its first checkpoint from a clean checkout.
        new_branch = "lab/continuity-new"
        git(ws, "checkout", "-b", new_branch, remote)
        C.atomic_json(C.ws_meta_path(ws), dict(m, branch=new_branch, head_at_creation=remote))
        assert status()["last_known_upstream"] is None
        assert not sync()["merged"] and "push" not in publish()
        (repo / "New.lean").write_text("theorem new_branch : True := trivial\n")
        local = publish(push=False)
        sent = publish()
        assert not sent["committed"] and sent["push"]["pushed"] and sent["commit"] == local["commit"], sent
        assert status()["last_known_upstream"] == local["commit"]
        git(ws, "checkout", branch)
        C.atomic_json(C.ws_meta_path(ws), m)

        # Notes stay in the workspace; the commit message says what changed, in the server's words.
        (repo / "thoughts.md").write_text("I suspect that this fails.\n")
        (repo / "New.lean").write_text("theorem added_here : True := trivial\n")
        made = publish(push=False)
        assert made["files"] == ["New.lean"] and made["not_published"] == ["thoughts.md"], made
        text = git(ws, "log", "-1", "--format=%B")
        assert text.startswith("Add New.lean") and "Adds: added_here" in text and "suspect" not in text, text
        assert (repo / "thoughts.md").exists()
        (repo / "thoughts.md").unlink()
        git(ws, "reset", "-q", "--hard", remote if git(ws, "rev-parse", "HEAD~1").strip() == remote else "HEAD~1")

        # A clean checkout does not bypass the case-bank guard, even with a later deletion.
        (repo / "packet.json").write_bytes(b"\0" + C.PROTECTED_MARKERS[0] + b"\0")
        refused(publish, "protected case-bank material")
        git(ws, "add", "packet.json")
        git(ws, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-m", "packet")
        (repo / "packet.json").unlink()
        git(ws, "add", "-u")
        git(ws, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-m", "remove packet")
        refused(publish, "protected case-bank marker")
        with patch.object(C, "get_ws", return_value=dict(m, branch="main")):
            refused(lambda: C.publish(who, ws, bound=dict(own, role="lead")), "protected branch")
        assert shell_git("--git-dir", str(origin), "rev-parse", branch, cwd=root) == remote

print("PASS workspace identity, fetch and fast-forward failures, push retry, divergence and publication protections")
