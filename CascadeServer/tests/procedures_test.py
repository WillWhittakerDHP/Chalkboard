"""Build, trace and replay the installed research instructions without a service or checkout at read time."""
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
SERVER = REPO / "CascadeServer"
sys.path.insert(0, str(SERVER / "gateway"))
from cascade_gateway import procedures as P  # noqa: E402


class Procedures(unittest.TestCase):
    def test_source_trace(self):
        steps = json.loads((SERVER / "deploy/steps.json").read_text())["steps"]["60"]
        inputs = [*steps["inputs"], *steps["installs"]]
        reached = json.loads((REPO / "GUIDANCE/reachable.json").read_text())
        for key, row in P.catalog().items():
            source = row["source"]
            self.assertIn(source, reached)
            self.assertTrue(any(source.startswith(i) if i.endswith("/") else i == source for i in inputs), source)
            span = row["span"]
            lines = (REPO / source).read_text().splitlines(True)
            first, = (n for n, line in enumerate(lines) if line.startswith(span["from"]))
            raw = "".join(lines[first:first + span["lines"]])
            self.assertEqual(row["digest"], hashlib.sha256(raw.encode()).hexdigest())
            self.assertNotRegex(row["text"], r"\.md\b|^tools:|mcp__Cascade_|\bENGINEERING\b")
            self.assertLessEqual(set(row["see_also"]), set(P.catalog()))
            self.assertTrue(P.fragment(key)["text"])
        self.assertIsNone(P.fragment("../ENGINEERING.md"))

    def test_whole_briefs(self):
        tools = json.loads((SERVER / "config/surface.json").read_text())["tools"]
        agents = {p.stem.removeprefix("cascade-"): p for p in (REPO / ".claude/agents").glob("*.md")}
        self.assertEqual(set(agents), set(P.ROLES))
        for role, path in agents.items():
            brief = P.fragment("role:" + role)
            front, body = path.read_text().split("\n---\n", 1)
            named = set(re.findall(r"mcp__Cascade_Lab__(\w+)", front))
            self.assertTrue(brief["tools"])
            self.assertLessEqual(set(brief["tools"]), named & set(tools))
            if role in {"architect", "teacher", "migration-assistant", "banker"}:
                self.assertTrue(brief["unavailable"])
            else:
                self.assertFalse(brief["unavailable"])
            if role != "migration-assistant":
                self.assertEqual(named, set(brief["tools"]))
                self.assertEqual(brief["digest"], hashlib.sha256(body.lstrip().encode()).hexdigest())
                self.assertEqual({p["id"] for p in brief["mandatory"]},
                                 {"answer", "conditions", "recovery", "safeguards", "specialists", "disposition",
                                  "visibility", "search-limits"})
                self.assertIn("jury", brief["see_also"])
        self.assertIn("promotion", P.fragment("role:archivist")["see_also"])
        self.assertIn("RECONSTRUCT", P.fragment("role:teacher")["text"])
        self.assertIn("own migration", " ".join(P.fragment("role:lexicographer")["holds"]))
        self.assertIn("witness", P.fragment("assess-answer")["text"])
        self.assertIn("no engineering authority", P.fragment("role:migration-assistant")["text"])
        self.assertNotRegex(json.dumps(P.fragment("role:migration-assistant")), r"ops_\w+|release_publish|Routine [1-79]")

    def test_phases(self):
        for phase in "ABCD":
            brief = P.fragment("phase:" + phase)
            self.assertIn("Phase " + phase, brief["text"])
            skill = next(r for r in brief["mandatory"] if r["id"] in (f"skill:{phase}", "start:D"))
            self.assertIn("Stop on compaction", skill["text"])
            self.assertIn("commission_status", skill["text"])
        self.assertTrue(P.fragment("phase:C")["holds"])
        self.assertIn("jury", {r["id"] for r in P.fragment("phase:C")["mandatory"]})
        phase_d = P.fragment("phase:D")
        self.assertIn("Will decides when", phase_d["text"])
        self.assertEqual(phase_d["requires"], ["start:D"])
        for row in (phase_d, *phase_d["mandatory"]):
            with self.subTest(section=row["id"]):
                holds = " ".join(row["holds"])
                self.assertIn("Phase D remains closed", holds)
                self.assertIn("launch", holds)
                self.assertIn("land", holds)
                self.assertIn("main", holds)
        self.assertNotIn("Phase D", " ".join(P.fragment("skill:A")["holds"]))

    def test_host_messaging(self):
        for key in ("role:architect", "collaboration"):
            with self.subTest(key):
                row = P.fragment(key)
                self.assertIn("SendMessage", row["text"])
                self.assertNotIn("SendMessage", row.get("tools", []))
                gaps = " ".join(row["unavailable"])
                self.assertIn("SendMessage is host-only", gaps)
                self.assertIn("answer to the lead", gaps)

    def test_role_limits(self):
        self.assertIn('workspace="isolated"', P.fragment("conditions")["text"])
        self.assertIn("Run by invitation", P.fragment("role:teacher")["text"])
        self.assertIn("first_reading", " ".join(P.fragment("role:teacher")["unavailable"]))
        self.assertIn("Before opening", P.fragment("jury")["text"])
        bank = P.fragment("role:banker")
        for term in ("status.chain_ok", "completed", "failed", "withdrawn"):
            self.assertIn(term, bank["text"])
        self.assertIn("bank_close requires", " ".join(bank["unavailable"]))
        self.assertIn("read-only", P.fragment("assess-remit")["text"])
        for key in ("assess-collaboration", "assess-answer"):
            self.assertIn("Do not apply", " ".join(P.fragment(key)["holds"]))
            self.assertIn("assess-scope", P.fragment(key)["requires"])

    def test_assess_limits(self):
        brief = P.fragment("role:migration-assistant")
        readings = {row["id"]: row["text"] for row in brief["mandatory"]}
        with self.subTest("working conditions and evidence"):
            self.assertLessEqual({"answer", "conditions", "recovery", "safeguards"}, set(readings))
            for rule in ("Never borrow", "Never publish sealed claims", "Tool availability grants nothing"):
                self.assertIn(rule, readings["conditions"])
            self.assertIn("What it did not check", readings["answer"])
        with self.subTest("mechanical scope"):
            self.assertIn("Only mechanical ports are yours", readings["assess-authority"])
            self.assertIn("the research decides", readings["assess-authority"])
        with self.subTest("proof referral"):
            self.assertFalse({"lean_check", "file_write", "workspace_publish"} & set(brief["tools"]))
            gaps = " ".join(brief["unavailable"])
            for term in ("M2", "lean_check", "Formalizer"):
                self.assertIn(term, gaps)
        for row in (brief, *(r for r in brief["mandatory"] if r["id"].startswith("assess-"))):
            with self.subTest(row["id"]):
                holds = " ".join(row["holds"])
                self.assertIn("Never land a pointer", holds)
                self.assertIn("Do not apply", holds)
                self.assertIn("own migration", holds)
                self.assertIn("port", holds)
                self.assertIn("bank", holds)

    def test_integration_limits(self):
        for key in ("role:lexicographer", "composition"):
            with self.subTest(key):
                self.assertIn(P.PHASE_C, P.fragment(key)["holds"])

    def test_lead_skill_limits(self):
        draw = json.loads((SERVER / "config/surface.json").read_text())["tools"]["bank_draw"]
        self.assertNotIn("purpose", draw["parameters"])
        for phase in "AB":
            brief = P.fragment("phase:" + phase)
            skill = P.fragment("skill:" + phase)
            nested = next(r for r in brief["mandatory"] if r["id"] == skill["id"])
            with self.subTest(phase, clause="draw"):
                self.assertNotIn("your participant ID and a one-line purpose", skill["text"])
                self.assertIn("families", skill["text"].split("**Draws are independent.**")[1].splitlines()[0])
            with self.subTest(phase, clause="port"):
                self.assertNotIn("can port it", skill["text"])
                self.assertIn("ASSESS", skill["text"])
            for row in (skill, nested, brief):
                with self.subTest(phase, section=row["id"]):
                    gaps = " ".join(row["unavailable"])
                    self.assertIn("bank_draw", gaps)
                    self.assertIn("purpose", gaps)
                    self.assertIn("launcher", gaps)
                    self.assertIn("port", gaps)
                    self.assertIn("ASSESS", " ".join(row["holds"]))

    def test_missing_mandatory(self):
        rows = dict(P.catalog())
        with patch.object(P, "catalog", return_value=rows):
            del rows["conditions"]
            with self.assertRaises(KeyError):
                P.fragment("role:critic")
            rows["conditions"] = {"requires": ["role:critic"]}
            with self.assertRaises(ValueError):
                P.fragment("role:critic")

    def test_mixed_page(self):
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            for page in {"GUIDANCE/reachable.json", *(p["source"] for p in P.catalog().values())}:
                (tree / page).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(REPO / page, tree / page)
            runbook = tree / P.SPECIALISTS / "MIGRATION_RUNBOOK.md"
            runbook.write_text("Engineering change before mixed page\n" + runbook.read_text())
            self.assertEqual(P.build(tree), P.catalog())
            runbook.write_text(runbook.read_text().replace("## Routine 8:", "## other:"))
            with self.assertRaises(ValueError):
                P.build(tree)

    def test_install(self):
        with tempfile.TemporaryDirectory() as tmp:
            gateway = Path(tmp)
            (gateway / "COMMIT").write_text("a" * 40)
            surface = gateway / "surface.json"
            shutil.copyfile(SERVER / "config/surface.json", surface)
            command = [sys.executable, "-I", "-B", P.__file__, REPO, gateway]
            subprocess.run(command, check=True)
            self.assertEqual(P._load(gateway), P.catalog())
            target = gateway / "procedures.json"
            generated = target.read_bytes()
            subprocess.run(command, check=True)
            self.assertEqual(target.read_bytes(), generated)
            for name in ("COMMIT", "surface.json", "procedures.json"):
                path = gateway / name
                original = path.read_bytes()
                path.write_bytes(original.replace(b"specialist", b"other", 1) if name == "procedures.json" else b"{}")
                with self.assertRaises(ValueError):
                    P._load(gateway)
                path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
