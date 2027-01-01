#!/usr/bin/python3 -I
"""Work's scheduled reader. No web handler, generic proxy, provider or issue writer.

A source is committed only after its final page. Event time answers date searches.
First observation, including late events, answers "since I was here".
"""
import argparse
from collections import defaultdict
from datetime import datetime, timezone, timedelta
import hashlib
import http.client
import importlib.machinery
import importlib.util
import json
import os
from pathlib import Path
import re
import socket
import sqlite3
import tempfile
import time
from urllib.parse import urlencode

SRC = Path("/opt/cascade/src")
CHALK = "https://github.com/WillWhittakerDHP/Chalkboard"
REPOS = ("cascade", "scheduler", "cascade-publication")
GROUPS = ("Migration", "Companion", "Research tools", "Memory", "Scheduler", "Other work")
LIMIT = 10_000
SHA = re.compile("[0-9a-f]{40}")


def iso(dt):
    return dt.astimezone(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def parsed(s):
    dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
    if not dt.tzinfo:
        raise ValueError("missing time zone")
    return dt


def digest(*parts):
    return hashlib.sha256(json.dumps(parts, sort_keys=True).encode()).hexdigest()


def title(value, default):
    # Avoid echoing destinations, access strings, reports and formatting in a heading.
    if not isinstance(value, str) or not 0 < len(value) <= 180 or not value.isprintable():
        return default
    if re.search(r"(@|[/&=<>\x60]|\?(?=\S)|\w{32}|\.[a-z]\w+\b|bearer|token:|password:|secret:)", re.sub(r"(?i)\bcascadelab\.dev\b", "Cascade", value), re.I):
        return default
    return value


def open_db(path):
    db = sqlite3.connect(path)
    db.execute("PRAGMA secure_delete=ON")
    db.executescript("""
    CREATE TABLE IF NOT EXISTS snapshots(source TEXT PRIMARY KEY, start TEXT, through TEXT,
                                      items TEXT, gap TEXT, note TEXT);
    CREATE TABLE IF NOT EXISTS history(source TEXT, id TEXT, item TEXT, at TEXT, seen TEXT,
                                    summary TEXT, PRIMARY KEY(source,id));
    CREATE TABLE IF NOT EXISTS pending(issue TEXT, id TEXT, item TEXT, PRIMARY KEY(issue,id));
    """)
    return db


class Snapshot:
    def __init__(self, db, name, now):
        self.db, self.name, self.now = db, name, now
        row = db.execute("SELECT through,items FROM snapshots WHERE source=?", (name,)).fetchone()
        self.through, self.old = (row[0], json.loads(row[1])) if row else (None, {})
        self.items, self.events, self.note = {}, {}, ""
        self.purge = False

    def add(self, key, **fields):
        row = self.items[key] = dict(fields, id=key, source=self.name)
        return row

    def event(self, key, item, at, summary):
        self.events[key] = (item, iso(parsed(at)), summary)

    def save(self):
        with self.db as db:
            if self.purge:
                # A reading lock can withdraw a report while leaving its item visible.
                # Match the complete, authorized registry projection, including corrections.
                db.execute("DELETE FROM history WHERE source=? AND id NOT IN (SELECT value FROM json_each(?))",
                           (self.name, json.dumps(list(self.events))))
            if self.name == "registry":
                for issue, key, item in db.execute("SELECT issue,id,item FROM pending").fetchall():
                    if key not in self.events or self.items.get(item, {}).get("issue") != issue:
                        db.execute("DELETE FROM pending WHERE issue=? AND id=?", (issue, key))
            for key, (item, at, line) in self.events.items():
                if item not in self.items:
                    continue
                fresh = db.execute("INSERT OR IGNORE INTO history VALUES(?,?,?,?,?,?)",
                                   (self.name, key, item, at, self.now, line))
                if self.name == "registry":
                    if not fresh.rowcount:
                        db.execute("UPDATE history SET summary=?,at=? WHERE source=? AND id=?",
                                   (line, at, self.name, key))
                    issue = self.items[item].get("issue")
                    if issue and (fresh.rowcount or self.old.get(item, {}).get("issue") != issue):
                        db.execute("INSERT OR IGNORE INTO pending VALUES(?,?,?)", (issue, key, item))
            db.execute("""INSERT INTO snapshots VALUES(?,?,?,?,NULL,?)
                       ON CONFLICT(source) DO UPDATE SET through=excluded.through,
                       items=excluded.items,gap=NULL,note=excluded.note,start=coalesce(start,excluded.start)""",
                       (self.name, self.now, self.now, json.dumps(self.items), self.note))


def collect(db, name, now, read):
    view = Snapshot(db, name, now)
    try:
        read(view)
        view.save()
        return view.items
    except Exception as exc:
        # A failed page cannot close work, move a cursor or expose exception text.
        with db:
            db.execute("""INSERT INTO snapshots VALUES(?,NULL,NULL,'{}',?,'')
                         ON CONFLICT(source) DO UPDATE SET gap=excluded.gap""",
                       (name, "Source unavailable or incomplete. Last successful cutoff retained."))
        print(name, "incomplete:", type(exc).__name__, flush=True)
        return {}


def registry_page(offset, snapshot):
    connection = http.client.HTTPConnection("research", timeout=15)
    with socket.socket(socket.AF_UNIX) as sock:
        sock.settimeout(15)
        sock.connect("/run/cascade-research/research.sock")
        connection.sock = sock
        connection.request("POST", "/work/export", json.dumps({"offset": offset, "limit": 100, **({"snapshot": snapshot} if snapshot else {})}),
                           {"Content-Type": "application/json"})
        response = connection.getresponse()
        if response.status != 200:
            raise ValueError("registry refused")
        return json.loads(response.read(8 << 20))


def registry(view, page=registry_page):
    offset, snapshot = 0, None
    view.purge = True
    view.note = "Earlier openings and host activity unavailable unless recorded by the registry."
    for _ in range(100):
        result = page(offset, snapshot)
        snapshot = result.get("snapshot")
        for row in result["items"]:
            fields = {k: row[k] for k in ("commission", "stage", "assignment", "updated", "opened",
                      "blocked", "owner", "role", "checkpoint", "next", "workspace_eligible", "change",
                      "provider", "hold") if k in row}
            if re.fullmatch(re.escape(CHALK) + r"/issues/[1-9]\d*", row.get("issue") or ""):
                fields["issue"] = row["issue"]
            # Session declarations come solely from public_links, never registry storage.
            if row["id"] in view.items:
                raise ValueError("moved during pagination")
            view.add(row["id"], title=title(row["title"], "Commission " + row["commission"]), **fields)
        for event in result["events"]:
            view.event(event["id"], event["item"], event["at"], event["summary"])
        offset = result.get("next_offset")
        if offset is None:
            return
    raise ValueError("registry page budget")


def records(path, match=None):
    if not path.is_dir():
        raise OSError("missing directory")
    for i, p in enumerate(path.glob("*.json")):
        if match and not match.fullmatch(p.stem):
            continue
        if i >= LIMIT or p.is_symlink() or p.stat().st_size > 4 << 20:
            raise ValueError("record budget")
        yield p, json.loads(p.read_text())


def workspaces(view, registry_items, path=Path("/srv/cascade/state/gateway/workspaces")):
    if view.db.execute("SELECT gap FROM snapshots WHERE source='registry'").fetchone()[0]:
        raise ValueError("registry unavailable")
    view.purge = True
    view.note = "Current permitted associations only. Activity between snapshots may be missed."
    by_commission = {r["commission"]: r for r in registry_items.values() if r.get("workspace_eligible")}
    for _, row in records(path):
        parent = by_commission.get(row.get("commission"))
        if not parent or row.get("system") or row.get("retired_at") or row.get("kind") in ("lessons", "page"):
            continue
        if parsed(row["created_at"]) < parsed(parent["opened"]) or not re.fullmatch("[a-z0-9-]{1,31}", row["ws"]):
            continue
        key = "workspace:" + row["ws"] + ":" + row["created_at"]
        view.add(key, title="Workspace " + row["ws"], parent=parent["id"], commission=row["commission"],
                 stage="available", updated=row.get("last_used_at") or row["created_at"])
        view.event(key, key, row["created_at"], "The commission gained a workspace where its investigators can continue their work.")


def activity(view, registry_items, path=Path("/srv/cascade/state/usage")):
    """Like gateway.usage.last_calls, but only observable workspace actions.

    Only the latest successful observation on the present opening survives.
    Never ingest arguments, connection data, errors, questions or reading activity.
    """
    view.note = "Latest permitted workspace operation by an issued participant, not host presence."
    if not path.is_dir() or view.db.execute("SELECT gap FROM snapshots WHERE source='registry'").fetchone()[0]:
        raise OSError("usage coverage unavailable")
    by_id = {r["commission"]: r for r in registry_items.values() if r.get("workspace_eligible")}
    since = parsed(view.through) - timedelta(hours=1) if view.through else parsed(view.now) - timedelta(days=14)
    for r in by_id.values():
        old = view.old.get(r["id"])
        if old and old["assignment"] == r.get("assignment"):
            view.items[r["id"]] = old
    total = 0
    for f in sorted(path.glob("????-??-??.jsonl")):
        if not iso(since)[:10] <= f.stem <= view.now[:10]:
            continue
        if f.is_symlink():
            raise ValueError("unexpected usage path")
        total += f.stat().st_size
        if total > 128 << 20:
            raise ValueError("usage budget")
        with f.open() as log:
            for line in log:
                row = json.loads(line)
                if row.get("tool") not in ("file_edit", "file_write", "workspace_create", "workspace_publish",
                                            "workspace_sync", "lean_check", "lean_verify") or row.get("outcome") != "ok":
                    continue
                r = by_id.get(row.get("commission"))
                if not r or not row.get("participant") or row["participant"] not in r.get("assignment", "").split(", "):
                    continue
                wid, at = r["id"], iso(parsed(row["at"]))
                if r["opened"] <= at <= view.now and at > view.items.get(wid, {}).get("updated", ""):
                    view.items[wid] = {"updated": at, "assignment": r["assignment"]}


def releases(view, path=SRC / "VERSIONS.json"):
    current = json.loads(path.read_text())["cascade"]
    release = current["active_release"]
    if not re.fullmatch(r"[0-9]+(?:\.[0-9]+){2}", release):
        raise ValueError("unexpected release")
    transition = current.get("transition") or {}
    stage = "transition" if transition.get("open") else "current"
    key = "release"
    previous = view.old.get(key, {})
    row = view.add(key, title="Cascade " + release, stage=stage, updated=previous.get("updated", view.now),
                   links=[{"label": "Release registry", "url": CHALK + "/blob/main/VERSIONS.json"}])
    row["revision"] = digest(release, transition.get("from"), sorted(transition.get("open", [])))
    if stage == "transition":
        if re.fullmatch(r"CE-\d+", transition.get("commission", "")):
            row["commission"] = transition["commission"]
        row["next"] = "Check the release registry for the remaining migration steps before using the new release."
    if previous and previous.get("revision") != row["revision"]:
        row["updated"] = view.now
        view.event(view.now, key, view.now, "The release registry changed, so check the adopted version before continuing.")
    view.note = "Release snapshots only. Short transitions between reads may be missed."


def deployments(view, path=Path("/var/log/cascade/deploy.log")):
    view.items.update(view.old)
    view.note = "Recorded deployment outcomes only. Deployment does not imply verification."
    with path.open() as log:
        for i, line in enumerate(log):
            if i >= 100_000 or not line.endswith("\n"):
                raise ValueError("incomplete deployment log")
            at, *rest = line.rstrip().split("\t")
            data = dict(part.split("=", 1) for part in rest)
            sha, outcome = data["commit"], data["result"]
            if not SHA.fullmatch(sha) or outcome == "started":
                continue
            stage = "deployed" if outcome == "ok" else "failed" if outcome.startswith("failed") else "refused"
            key = "deploy:" + digest(sha, stage, at)
            view.add(key, title="Server deployment", stage=stage, updated=at,
                     links=[{"url": CHALK + "/commit/" + sha, "label": "Deployment revision"}])
            view.event(key, key, at, {"deployed": "The server installed a revision whose checks after deployment are recorded separately.",
                                     "failed": "The deployment failed before the server could confirm that every step succeeded.",
                                     "refused": "The server declined a deployment request before applying the change."}[stage])


def landings(view, path=Path("/var/lib/cascade-land/results"), policy=SRC / "CascadeServer/config/landing.json"):
    view.items.update(view.old)
    view.note = "Only successful retained landing records are imported. Branch deletion is not evidence."
    repos = json.loads(policy.read_text())["repositories"]
    for p, row in records(path):
        if row.get("state") != "landed" or row.get("outcome") != "on main" or row.get("repository") != "cascade":
            continue
        sha = row["landed"]
        if SHA.fullmatch(sha):
            key = "land:" + sha
            at = iso(datetime.fromtimestamp(p.stat().st_mtime, timezone.utc))
            base = "https://github.com/" + repos["cascade"]["slug"] + "/commit/"
            links = [{"url": base + sha, "label": "Landed revision"}]
            if SHA.fullmatch(row.get("source") or ""):
                links.append({"url": base + row["source"], "label": "Source revision"})
            view.add(key, title="Chalkboard change", stage="landed", updated=at, links=links)
            view.event(key, key, at, "The checked change reached the main branch and its deployment remains a separate step.")


def verification(view, path=Path("/var/log/cascade/ops")):
    # Match cascade-ops.e2e_evidence. A subset or a missing live revision proves nothing.
    view.note = "Only recorded whole runs against a known installed revision are included."
    view.items.update(view.old)
    argv = ["timeout", "--kill-after=120", "4500", "bash", str(SRC / "CascadeServer/tests/e2e.sh")]
    for p, row in records(path, re.compile(r"(?:deploy|e2e)-\d{8}T\d{6}Z-[0-9a-f]{6}")):
        whole = "e2e_exit" in row if row.get("kind") == "deploy" else row.get("argv") == argv
        sha = row.get("live") or ""
        at = row.get("e2e_finished_at") or row.get("finished_at")
        if whole and SHA.fullmatch(sha) and at and row.get("e2e_result"):
            key = "verification:" + p.stem
            ok = row.get("outcome") == "ok" and row["e2e_result"]["failed"] == 0
            view.add(key, title="Server verification", stage="verified" if ok else "failed", updated=at,
                     links=[{"url": CHALK + "/commit/" + sha, "label": "Tested revision"}])
            view.event(key, key, at, "The installed revision passed the complete server test suite." if ok else
                       "The installed revision did not pass the complete server test suite.")


def github_reader(path):
    loader = importlib.machinery.SourceFileLoader("cascade_github", str(path))
    hub = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
    loader.exec_module(hub)
    return hub


def github_client(name, hub=None):
    """Read-only installation, restricted to the repository in the deployed landing policy."""
    hub = hub or github_reader("/usr/local/sbin/cascade-github")
    repo = hub.policy()["repositories"][name]
    token = hub.token(repo["slug"], repo["id"], {"contents": "read", "issues": "read"})
    base = "/repos/" + repo["slug"]
    end = time.monotonic() + 100
    budget = 120

    def read(path):
        nonlocal budget
        for attempt in range(2):
            if time.monotonic() > end or budget <= 0:
                raise TimeoutError("GitHub read budget")
            budget -= 1
            try:
                return hub.call("GET", base + path, token, timeout=12)
            except hub.Refused as exc:
                if attempt or (exc.code is not None and exc.code < 500):
                    raise
                time.sleep(1)
    meta = read("")
    if meta["id"] != repo["id"] or meta["private"] or meta["full_name"] != repo["slug"]:
        raise ValueError("no public repository")
    return repo, read


def pages(read, path, **params):
    for page in range(1, 101):
        rows = read(path + "?" + urlencode(dict(params, page=page, per_page=100)))
        if not isinstance(rows, list):
            raise ValueError("invalid page")
        yield from rows
        if len(rows) < 100:
            return
    raise ValueError("pagination budget")


ACTIONS = {"closed": "The issue was closed on GitHub and its previous discussion remains available there.",
           "reopened": "The issue reopened on GitHub and needs another look before it can be resolved.",
           "assigned": "GitHub recorded a new assignment for this issue.",
           "unassigned": "GitHub removed an assignment for this issue.",
           "blocked_by_added": "A new dependency must be resolved before this issue can proceed.",
           "blocked_by_removed": "GitHub removed one of the dependencies blocking this issue."}


def public_links(issue, registered):
    """Only an explicit public destination on the canonical, Owner-authored record.

    Neither a bare URL nor a quoted comment nor a share link declares a session.
    The source can withdraw permission by removing the declaration.
    """
    if not registered or (issue.get("user") or {}).get("id") != 141931024:
        return []
    destinations = {
        "ChatGPT": r"chatgpt\.com/c/[a-zA-Z0-9_-]+",
        "Claude": r"claude\.ai/chat/[a-zA-Z0-9_-]+",
        "Claude Code": r"claude\.ai/code/session_[a-zA-Z0-9_-]+",
        "Codex": r"chatgpt\.com/codex/tasks/[a-zA-Z0-9_-]+",
    }
    links = {}
    # One contiguous declaration block at the head, below the canonical heading.
    lines = (issue.get("body") or "").splitlines()
    if not lines or issue.get("html_url", "") not in lines[0] or not issue.get("html_url"):
        return []
    for line in lines[1:33]:
        match = re.fullmatch(r"Public original thread: (planning|investigator|implementation|review) "
                             r"· (current|previous) · ([A-Za-z ]+) · https://(\S{1,480})", line)
        if not match:
            break
        role, state, provider, path = match.groups()
        if provider not in destinations or not re.fullmatch(destinations[provider], path):
            continue
        key = role, path
        link = dict(kind="thread", role=role, previous=state == "previous", provider=provider, url="https://" + path)
        if links.setdefault(key, link) != link:
            links[key] = None
    return [link for link in links.values() if link]


def github(view, registry_items, client=github_client):
    name = view.name.split(":")[1]
    repo, read = client(name)
    root = "https://github.com/" + repo["slug"]
    prefix = view.name + ":"
    view.note = "Issue events plus branch snapshots. Deleted branches do not prove a landing."
    refs = defaultdict(list)
    for r in registry_items.values():
        if r.get("issue"):
            refs[r["issue"]].append(r)
    registered = {u for u, rows in refs.items() if len(rows) == 1 and rows[0].get("workspace_eligible")}
    # Reconcile all issues daily and whenever a new unlabelled registration is seen.
    old_urls = {r.get("issue") for r in view.old.values()}
    full = (not view.through or view.through[:10] != view.now[:10] or
            any(u.startswith(root + "/issues/") and u not in old_urls for u in refs) or
            any(u.startswith(root + "/issues/") for u in registered))
    since = {} if full else {"since": iso(parsed(view.through) - timedelta(minutes=30))}
    if not full:
        view.items = {k: dict(v, links=[]) for k, v in view.old.items() if v.get("issue")}
    for issue in pages(read, "/issues", state="all", sort="updated", direction="asc", **since):
        if "pull_request" in issue:
            continue
        num = str(int(issue["number"]))
        key, url = prefix + num, root + "/issues/" + num
        labels = {l["name"] for l in issue["labels"]}
        if not labels.intersection(("owner-action", "engineering", "alert")) and url not in refs and key not in view.old:
            continue
        if key in view.items and view.items[key]["updated"] > issue["updated_at"]:
            continue
        opened = issue["state"] == "open"
        dependencies = []
        summary = issue.get("issue_dependencies_summary") or {}
        if summary.get("total_blocked_by"):
            dependencies = [prefix + str(int(other["number"])) for other in
                            pages(read, "/issues/" + num + "/dependencies/blocked_by")
                            if other["repository_url"] == "https://api.github.com/repos/" + repo["slug"]]
        handles = sorted(a["login"] for a in issue.get("assignees", []) if re.fullmatch("[A-Za-z0-9-]{1,39}", a["login"]))
        row = view.add(key, issue=url, title=title(issue["title"], repo["slug"].split("/")[1] + " issue " + num),
                       updated=issue["updated_at"], stage=issue["state"], assignment=", ".join(handles),
                       owner=opened and "owner-action" in labels, alert=opened and "alert" in labels,
                       blocked=opened and bool(summary.get("open_blocked_by") or "blocked" in labels),
                       depends=dependencies, project=repo["slug"], links=public_links(issue, url in registered and issue.get("html_url") == url))
        if row["owner"]:
            row["next"] = "Review the request and recommendation in the original issue before deciding."
        view.event(key + ":opened", key, issue["created_at"], "GitHub recorded a new issue with the original request and discussion in one place.")
    # Event snapshots catch complete close / reopen intervals between consecutive visits.
    # Read every page, including the overlap, irrespective of response order.
    changes = {}
    for event in pages(read, "/issues/events"):
        number = (event.get("issue") or {}).get("number")
        key = prefix + str(number)
        kind = event["event"]
        if key not in view.items:
            continue
        line = ACTIONS.get(kind)
        if kind in ("labeled", "unlabeled") and event["label"]["name"] in ("owner-action", "blocked"):
            who = "a request for Will" if event["label"]["name"] == "owner-action" else "a blocker"
            line = "GitHub " + ("recorded " if kind == "labeled" else "removed ") + who + " on this issue."
        if line:
            eid = prefix + "event:" + str(int(event["id"]))
            view.event(eid, key, event["created_at"], line)
            if kind not in ("unlabeled", "blocked_by_removed"):
                changes[key] = max(changes.get(key, ("", 0)), (event["created_at"], int(event["id"])))
    for key, (_, event_id) in changes.items():
        view.items[key]["change"] = str(event_id)
    for branch in pages(read, "/branches"):
        b, sha = branch["name"], branch["commit"]["sha"]
        if b in repo["protected"] or not SHA.fullmatch(sha):
            continue
        key = prefix + "branch:" + digest(b)
        previous = view.old.get(key, {})
        link = {"url": root + "/commit/" + sha, "label": "Branch revision"}
        changed = [link] != previous.get("links")
        row = view.add(key, title=title(b.replace("/", " › "), "Repository branch"), project=repo["slug"],
                       updated=view.now if changed else previous["updated"], stage="observed", links=[link])
        if previous and changed:
            view.event(digest(key, view.now, sha), key, row["updated"], "The branch now points to a different revision whose changes can be reviewed on GitHub.")
    for key, row in view.old.items():
        if key not in view.items and not row.get("issue"):
            view.items[key] = dict(row, stage="unavailable")


def history_batch(db, issue, verified, comments):
    """Fixture-only checkpoint preview. No POST. Only exact issue matches can acknowledge delivery.

    The authorized reporter supplies the verified canonical issue and its trusted
    updates. An existing update carrying a stable marker covers the same event.
    """
    if issue != verified or not re.fullmatch(re.escape(CHALK) + "/issues/[1-9][0-9]*", issue):
        raise ValueError("wrong issue")
    if db.execute("SELECT gap FROM snapshots WHERE source='registry'").fetchone()[0]:
        return ""
    existing = {m for c in comments if c["issue"] == issue for m in
                re.findall(r"<!-- cascade-work:([a-f0-9]{64}) -->", c["body"])}
    lines = []
    with db:
        for key, when, summary in db.execute("""
          SELECT p.id,h.at,h.summary FROM pending p JOIN history h
          ON h.source='registry' AND h.id=p.id AND h.item=p.item WHERE p.issue=? ORDER BY h.at,p.id""", (issue,)):
            marker = digest(issue, key)
            if marker in existing:
                db.execute("DELETE FROM pending WHERE issue=? AND id=?", (issue, key))
            else:
                lines.append(f"- {when} {summary} <!-- cascade-work:{marker} -->")
    return "\n".join(lines[:20])


def group(row):
    if row["source"] == "releases" and row["stage"] == "transition":
        return "Migration"
    if row.get("project", "").endswith("/Cascade-Scheduler"):
        return "Scheduler"
    for pattern, name in ((r"migrat\w*", "Migration"), ("companion", "Companion"), ("memory", "Memory"),
                          ("scheduler", "Scheduler"), ("investigator|research tools|instruments", "Research tools")):
        if re.search(r"\b(?:" + pattern + r")\b", row["title"], re.I):
            return name
    return "Other work"


def feed(db, editing=False):
    sources, items, events, observed = [], {}, [], {}
    revisions = defaultdict(list)
    for name, start, through, data, gap, note in db.execute("SELECT * FROM snapshots ORDER BY source"):
        sources.append(dict(id=name, start=start, through=through, gap=gap, note=note))
        if gap and (name in ("registry", "workspaces") or name.startswith("github:")):
            continue  # fail closed for revocable associations
        if name == "activity":
            observed = {} if gap else json.loads(data)
            continue
        for key, item in json.loads(data).items():
            if item.pop("workspace_eligible", None) and key in observed:
                if observed[key]["assignment"] == item.get("assignment"):
                    item["updated"] = max(item["updated"], observed[key]["updated"])
            item.pop("revision", None)
            for link in item.get("links", []):
                link.setdefault("kind", "evidence")
                if link["kind"] == "evidence" and link["url"].startswith(CHALK + "/commit/"):
                    revisions[link["url"]].append(key)
            items[key] = item
    for source, key, item, at, seen, summary in db.execute("SELECT * FROM history ORDER BY at DESC,id"):
        if item in items:
            url = items[item].get("issue") or next((l["url"] for l in items[item].get("links", [])
                                                     if l["kind"] == "evidence"), None)
            events.append(dict(source=source, id=key, item=item, at=at, seen=seen, summary=summary, url=url))
    # A shared source revision supports a relationship, never a derived workflow state.
    for related in revisions.values():
        if len(related) > 1:
            for key in related:
                items[key].setdefault("related", []).extend(k for k in related if k != key)
    # An explicit issue with one current registration belongs under that opening.
    parents = defaultdict(list)
    for row in items.values():
        if row["source"] == "registry" and row.get("issue") and row["stage"] not in ("closed", "stopped"):
            parents[row["issue"]].append(row)
    groups = set()
    for row in items.values():
        if row.get("parent") in items:
            continue
        refs = parents.get(row.get("issue"), [])
        if row["source"].startswith("github:") and len(refs) == 1:
            row.update(parent=refs[0]["id"], commission=refs[0]["commission"])
            refs[0]["links"] = row.get("links", [])
        else:
            name = group(row)
            row["parent"] = "group:" + name
            groups.add(name)
    heads = [dict(id="group:" + name, title=name, group=True) for name in GROUPS if name in groups]
    return dict(sources=sources, items=heads + list(items.values()), events=events, editing=editing)


def publish(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        try:
            f.write(json.dumps(data, separators=(",", ":")).encode())
            f.flush()
            os.fsync(f.fileno())
            os.fchmod(f.fileno(), 0o644)
            os.replace(f.name, path)
        finally:
            Path(f.name).unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--state", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--editing", action="store_true")
    args = parser.parse_args()
    os.umask(0o077)
    db = open_db(args.state / "work.sqlite3")
    now = iso(datetime.now(timezone.utc))
    items = collect(db, "registry", now, registry)
    collect(db, "workspaces", now, lambda v: workspaces(v, items))
    collect(db, "activity", now, lambda v: activity(v, items))
    for read in (deployments, releases, landings, verification):
        collect(db, read.__name__, now, read)
    for name in REPOS:
        collect(db, "github:" + name, now, lambda v: github(v, items))
    publish(args.output, feed(db, args.editing))
    db.close()


if __name__ == "__main__":
    main()
