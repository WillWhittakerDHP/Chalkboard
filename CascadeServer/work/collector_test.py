"""CE-604 replay. Run python3 -IB CascadeServer/work/collector_test.py."""
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest
from urllib.parse import parse_qs, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parent))
import collector as c

WID = "registry:CE-604:one"
URL = c.CHALK + "/issues/55"
SHA = "e" * 40
SOURCE = "github:cascade"
SECRET = "https://chatgpt.com/c/do-not-publish"


def date(day):
    return c.iso(c.parsed("2027-01-01T00:00:00Z") + c.timedelta(days=day))


class Replay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.db = c.open_db(self.root / "db")
        self.addCleanup(lambda: self.db.close())
        self.day = 0
        self.outage = False
        self.event_pages = []
        self.reg = {}

    def fixtures(self, offset, snapshot):
        if offset:
            self.assertEqual(snapshot, "stable")
            return dict(items=[], events=[])
        transition = ["The implementation lead handed the work to another specialist.",
                      "The revised implementation is waiting for an independent review."]
        events = [dict(id="r" + str(i), item=WID, at=date(i+2), summary=line) for i, line in enumerate(transition)
                  if self.day >= i + 2]
        row = dict(id=WID, commission="CE-604", opened=date(0), updated=date(0),
                   title="CE-604 — Cascade Work — self-updating, nested tracker on CascadeLab.dev",
                   stage="review" if self.day >= 3 else "open", assignment="reviewer",
                   issue=URL, workspace_eligible=True, private=SECRET,
                   links=[{"url": SECRET}, {"thread": True, "url": SECRET + "?token=no"}])
        return dict(items=[row], events=events, next_offset=100, snapshot="stable")

    def request(self, url):
        path = urlsplit(url)
        page = int(parse_qs(path.query)["page"][0])
        if path.path == "/issues":
            if page == 2 and self.outage:
                raise OSError(SECRET)
            def issue(n, labels):
                return dict(number=n, title="Owner decision" if n == 1 else "Engineering request",
                            body=SECRET, state="closed" if n == 2 and self.day >= 8 else "open",
                            created_at=date(0), updated_at=date(min(8, self.day)),
                            labels=[{"name": l} for l in labels])
            if page == 1:
                return [issue(1, ["owner-action"])] + [issue(i, []) for i in range(3,102)]
            return [issue(2, ["alert"]), issue(102, ["engineering"])]
        if path.path == "/issues/events":
            self.event_pages.append(page)
            rows = [dict(id=i, issue={"number": n}, event=event, created_at=date(day)) for i,n,day,event in
                    [(3,2,8,"closed"), (2,102,6,"reopened"), (1,102,5,"closed")] if day <= self.day]
            if not rows:
                return []
            return rows + [rows[0]] * (100 - len(rows)) if page == 1 else rows[::-1]
        if path.path == "/branches":
            return [] if self.day else [dict(name="implementation", commit={"sha": SHA})]
        raise AssertionError(path)

    def tick(self, day):
        self.day = day
        now = date(day)
        self.reg = c.collect(self.db, "registry", now, lambda v: c.registry(v, self.fixtures))
        client = lambda n: (dict(slug=c.CHALK.split(".com/")[1], protected=["main"]), self.request)
        c.collect(self.db, SOURCE, now, lambda v: c.github(v, self.reg, client))
        log = self.root / "deploy.log"
        log.write_text(f"{date(7)}\tby={SECRET}\tcommit={SHA}\tresult=ok\n" if day >= 7 else "")
        c.collect(self.db, "deployments", now, lambda v: c.deployments(v, log))

    def test_unattended(self):
        for day in range(15):
            self.tick(day)
        snapshot = c.feed(self.db)
        self.assertFalse(snapshot["editing"])
        self.assertNotIn(SECRET, json.dumps(snapshot))
        rows = {i["id"]:i for i in snapshot["items"]}
        self.assertEqual(rows[WID]["stage"], "review")
        self.assertIn("CascadeLab.dev", rows[WID]["title"])
        self.assertTrue(rows[SOURCE+":1"]["owner"])
        self.assertEqual(rows[SOURCE+":2"]["stage"], "closed")
        self.assertEqual(rows[SOURCE+":55"]["parent"], WID)
        self.assertEqual(rows[SOURCE+":102"]["stage"], "open")
        self.assertEqual(rows[SOURCE+":102"]["change"], "2")
        self.assertIn(2, self.event_pages)
        self.assertFalse(any(r.get("stage") == "landed" for r in rows.values()))
        self.assertTrue(any(r.get("stage") == "unavailable" for r in rows.values()))
        events = snapshot["events"]
        self.assertEqual(len(events), len({e["id"] for e in events}))
        self.assertEqual(len(events), 4 + 3 + 2 + 1)  # opens, issue events, registry reports, deployment
        self.assertTrue(all(e["url"] for e in events))
        self.assertFalse(any(s["gap"] for s in snapshot["sources"]))
        c.publish(self.root / "feed.json", snapshot)
        self.assertEqual(snapshot, json.loads((self.root / "feed.json").read_text()))

    def test_failure_resume_and_rebuild(self):
        self.tick(0)
        self.outage = True
        self.tick(8)
        data = c.feed(self.db)
        status = next(s for s in data["sources"] if s["id"] == SOURCE)
        self.assertTrue(status["gap"])
        self.assertEqual(status["through"], date(0))
        self.assertFalse(any(r.get("source") == SOURCE for r in data["items"]))
        self.outage = False
        self.tick(14)
        recovered = [e for e in c.feed(self.db)["events"] if ":event:" in e["id"]]
        self.assertEqual(len(recovered), 3)
        self.assertTrue(all(e["seen"] == date(14) for e in recovered))
        copy = sqlite3.connect(self.root / "backup")
        self.db.backup(copy)
        self.db.close()
        copy.close()
        self.db = c.open_db(self.root / "backup")
        self.tick(65)
        self.assertEqual(recovered, [e for e in c.feed(self.db)["events"] if ":event:" in e["id"]])
        self.assertRaises(ValueError, c.history_batch, self.db, URL, URL + "1", [])
        batch = c.history_batch(self.db, URL, URL, [])
        self.assertEqual(len(batch.splitlines()), 2)
        self.assertNotIn(SECRET, batch)
        self.assertFalse(c.history_batch(self.db, URL, URL, [dict(issue=URL,body=batch)]))
        self.tick(66)
        self.assertFalse(c.history_batch(self.db, URL, URL, []))

    def test_workspace_and_purge(self):
        self.tick(3)
        path = self.root / "workspaces"
        path.mkdir()
        for i, start in enumerate([-1,1]):
            (path / f"{i}.json").write_text(json.dumps(dict(ws=f"sample-{i}", commission="CE-604",
                                                        created_at=date(start), created_by=SECRET)))
        c.collect(self.db, "workspaces", date(3), lambda v: c.workspaces(v, self.reg, path))
        data = json.dumps(c.feed(self.db))
        self.assertIn("sample-1", data)
        self.assertNotIn("sample-0", data)
        self.assertNotIn(SECRET, data)
        c.collect(self.db, "registry", date(4), lambda v: c.registry(v, lambda *_: dict(items=[], events=[])))
        c.collect(self.db, "workspaces", date(4), lambda v: c.workspaces(v, {}, path))
        self.assertFalse(c.history_batch(self.db, URL, URL, []))
        self.assertNotIn("sample-1", json.dumps(c.feed(self.db)))

    def test_installed_reader(self):
        server = Path(__file__).resolve().parents[1]
        reader = c.github_reader(server / "sbin/cascade-github")
        reader.POLICY = server / "config/landing.json"
        for name in c.REPOS:
            policy = reader.policy()["repositories"][name]
            requests = []
            reader.token = lambda *args: requests.append(args) or "fixture"
            def call(method, path, token, timeout):
                self.assertEqual(method, "GET")
                self.assertEqual(path, "/repos/"+policy["slug"])
                return dict(id=policy["id"], private=private, full_name=policy["slug"])
            reader.call = call
            private = False
            self.assertEqual(policy, c.github_client(name, reader)[0])
            self.assertEqual(requests, [(policy["slug"],policy["id"],{"contents":"read","issues":"read"})])
            private = True
            self.assertRaises(ValueError,c.github_client,name,reader)

    def test_public_links(self):
        lines = [
            "Public original thread: planning · previous · ChatGPT · https://chatgpt.com/c/one",
            "Public original thread: implementation · current · Codex · https://chatgpt.com/codex/tasks/two",
            "Public original thread: review · current · Claude · https://claude.ai/chat/three",
            "Public original thread: investigator · current · Claude Code · https://claude.ai/code/session_four",
        ]
        issue = dict(user={"id":141931024}, html_url=URL, body=URL+"\n"+"\n".join(lines + lines))
        self.assertFalse(c.public_links(issue, False))
        self.assertFalse(c.public_links(dict(issue, user={"id":2}), True))
        self.assertFalse(c.public_links(dict(issue, html_url="https://other"), True))
        self.assertFalse(c.public_links(dict(issue, body=URL+"\nQuoted\n"+lines[0]), True))
        self.assertEqual(len(c.public_links(issue, True)), 4)
        ambiguous = lines[0] + "\n" + lines[0].replace("previous", "current")
        self.assertFalse(c.public_links(dict(issue, body=URL+"\n"+ambiguous), True))
        for bad in ("chatgpt.com.evil/c/private", "chatgpt.com/share/private", "chatgpt.com/c/one?token=bad",
                    "user@chatgpt.com/c/private", "chatgpt.com/c/private#fragment"):
            self.assertFalse(c.public_links(dict(issue, body=URL+"\n"+lines[0].replace("chatgpt.com/c/one",bad)), True))

        self.tick(1)
        def read(path):
            rows = self.request(path)
            if path.startswith("/issues?"):
                for r in rows:
                    if r["number"] == 55:
                        r.update(issue)
            return rows
        client = lambda n: (dict(slug=c.CHALK.split(".com/")[1], protected=["main"]), read)
        def reload(reg):
            c.collect(self.db, SOURCE, date(1), lambda v: c.github(v, reg, client))
            return next(i for i in c.feed(self.db)["items"] if i["id"] == SOURCE+":55")["links"]
        self.assertEqual(len(reload(self.reg)), 4)
        self.assertFalse(reload({}))
        self.assertFalse(reload(dict(self.reg, other=self.reg[WID])))
        issue["body"] = URL
        self.assertFalse(reload(self.reg))

    def test_activity(self):
        self.tick(5)
        rows = [dict(at=date(day), tool=tool, args=SECRET, commission="CE-604", participant=part, outcome="ok")
                for day,tool,part in [(4,"lean_check","reviewer"), (5,"question_act","reviewer"),
                                      (5,"file_write","other"), (5,"bank_read","reviewer")]]
        (self.root/"2027-01-05.jsonl").write_text("\n".join(map(json.dumps,rows)))
        c.collect(self.db, "activity", date(5), lambda v: c.activity(v, self.reg, self.root))
        data = c.feed(self.db)
        self.assertNotIn(SECRET, json.dumps(data))
        self.assertEqual(next(i for i in data["items"] if i["id"] == WID)["updated"], date(4))

    def test_withdrawn_report(self):
        self.tick(8)
        replacement = URL + "1"
        def snapshot(*args):
            data = self.fixtures(*args)
            for r in data["items"]:
                r.update(issue=replacement, workspace_eligible=False)
            data["events"] = data["events"][:1]
            return data
        c.collect(self.db, "registry", date(9), lambda v: c.registry(v, snapshot))
        self.assertNotIn("waiting for an independent review", json.dumps(c.feed(self.db)))
        self.assertFalse(c.history_batch(self.db, URL, URL, []))
        self.assertEqual(len(c.history_batch(self.db, replacement, replacement, []).splitlines()), 1)
        self.assertEqual(self.db.execute("SELECT count(*) FROM pending").fetchone()[0], 1)

    def test_releases(self):
        path = self.root / "versions"
        transition = dict(commission="CE-100", open=["one","two"])
        for day in range(3):
            path.write_text(json.dumps({"cascade":dict(active_release="1.0.0",transition=transition)}))
            rows = c.collect(self.db,"releases",date(day),lambda v: c.releases(v,path))
            self.assertEqual(rows["release"]["stage"], "transition" if day < 2 else "current")
            if day < 2:
                transition["open"].pop()
        self.assertEqual(len(c.feed(self.db)["events"]), 2)

    def test_evidence(self):
        p = self.root / "deploy-20270101T000000Z-123456.json"
        row = dict(kind="deploy", live=SHA, e2e_result={"failed":0}, finished_at=date(0), outcome="ok")
        for whole in (False, True):
            if whole:
                row["e2e_exit"] = 0
            p.write_text(json.dumps(row))
            got = c.collect(self.db, "verification", date(2), lambda v: c.verification(v, self.root))
            self.assertEqual(len(got), int(whole))
        self.tick(8)
        deployment = next(i for i in c.feed(self.db)["items"] if i.get("stage") == "deployed")
        self.assertTrue(set(got).issubset(deployment["related"]))


if __name__ == "__main__":
    unittest.main()
