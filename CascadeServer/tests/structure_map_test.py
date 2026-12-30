"""Static capability map. Run python3 CascadeServer/tests/structure_map_test.py."""
import ast
import json
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "CascadeServer/gateway"))
from cascade_gateway.structure_map import VERSION, build, conditions, consumers, project  # noqa: E402


def reach(graph, start, kinds=None):
    reached, stack = set(), [start]
    while stack:
        key = stack.pop()
        if key in reached:
            continue
        reached.add(key)
        for edge in graph[key]["edges"]:
            if kinds is None or edge["kind"] in kinds:
                stack.append(edge["target"])
    return reached


def edges(graph, node, kind):
    return [e for e in graph[node]["edges"] if e["kind"] == kind]


def at(graph, line, kind):
    node, = [k for k, v in graph.items() if v["kind"] == kind and v["span"][0] == line
             and v["source"].endswith("/app.py")]
    return node


class Cases(unittest.TestCase):
    def fixture(self, code, tools=("fixture",)):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            server = root / "CascadeServer"
            package = server / "gateway/cascade_gateway"
            package.mkdir(parents=True)
            (package / "app.py").write_text(code)
            (package / "helpers.py").write_text("def emit(x): return x\n")
            (server / "config").mkdir()
            data = {"tools": dict.fromkeys(tools, {}), "rest": {}, "services": {}}
            (server / "config/surface.json").write_text(json.dumps(data))
            return build(root)

    def test_occurrences_defaults_and_guards(self):
        code = """from . import helpers as H
raise RuntimeError("fixture must never be imported")
def choose(): return 2
@mcp.tool()
def fixture(choose=choose(), /, *, enabled=False):
    return (H.emit(choose) if enabled and choose or choose > 7
            else H.emit(1))
"""
        graph = self.fixture(code)
        self.assertNotIn("fixture must never be imported", json.dumps(graph))
        actual = Counter(r["kind"] for r in graph.values() if r["source"].endswith("/app.py"))
        expected = Counter(type(n).__name__ for n in ast.walk(ast.parse(code)) if isinstance(n, (ast.stmt, ast.expr)))
        self.assertEqual({k: actual[k] for k in expected}, expected)
        definitions = reach(graph, "py:app.fixture", {"part"})
        defaults = [e for k in definitions for e in edges(graph, k, "default")]
        self.assertEqual([e["when"] for e in defaults], ["omitted", "omitted"])
        self.assertTrue(any("py:app.choose" in reach(graph, d["target"]) for d in defaults))
        calls = [k for k in definitions for e in edges(graph, k, "call") if e["target"] == "py:helpers.emit"]
        self.assertEqual(len(set(calls)), 2)
        terms = [edges(graph, k, "condition")[0] for k in calls]
        self.assertEqual({t["when"] for t in terms}, {"true", "false"})
        self.assertEqual({t["target"] for t in terms}, {terms[0]["target"]})
        self.assertTrue(all(t["plane"] == "expression" for t in terms))
        short = [e for k in definitions - set(calls) for e in edges(graph, k, "condition")
                 if e["plane"] == "expression"]
        self.assertCountEqual([e["when"] for e in short], ["true", "false"])
        self.assertEqual(graph, self.fixture(code))

    def test_loop_transfers(self):
        graph = self.fixture("""@mcp.tool()
def fixture(xs):
    for x in xs:
        if x == 1:
            continue
        if x == 2:
            break
        save(x)
    else:
        finish()
    return 0
""")
        skip, stop = at(graph, 5, "Continue"), at(graph, 7, "Break")
        self.assertEqual(edges(graph, skip, "transfer")[0]["when"], "resume")
        self.assertEqual(edges(graph, stop, "transfer")[0]["when"], "leave")
        self.assertEqual(edges(graph, skip, "transfer")[0]["target"], edges(graph, stop, "transfer")[0]["target"])
        save = edges(graph, at(graph, 8, "Expr"), "condition")
        self.assertEqual({e["target"] for e in save if e["when"] == "not-taken"}, {skip, stop})
        finish = edges(graph, at(graph, 10, "Expr"), "condition")
        self.assertEqual({e["target"] for e in finish if e["when"] == "not-taken"}, {stop})
        self.assertIn("exhausted", [e["when"] for e in finish])
        self.assertEqual(edges(graph, at(graph, 11, "Return"), "condition"), [])

    def test_nested_expression_and_transfer_paths(self):
        graph = self.fixture("""@mcp.tool()
def fixture(enabled, xs):
    if enabled:
        if not xs:
            return []
    return [emit(x, y)
            for x in xs
            if keep(x)
            for y in items(x)
            if 0 < y < threshold(x)]
""")
        returned = at(graph, 6, "Return")
        self.assertEqual(edges(graph, returned, "condition")[0]["target"], at(graph, 5, "Return"))
        self.assertEqual(edges(graph, at(graph, 5, "Return"), "condition")[0]["when"], "true")
        self.assertEqual(edges(graph, at(graph, 4, "If"), "condition")[0]["when"], "true")
        call = at(graph, 6, "Call")
        index = conditions(graph)
        self.assertEqual(set(index), set(graph))
        self.assertEqual([e for e in index[call] if e["kind"] == "within"],
                         [{"target": at(graph, 6, "ListComp"), "kind": "within"}])
        chain = []
        while terms := edges(graph, call, "condition"):
            term, = terms
            chain.append((term["plane"], term["when"]))
            call = term["target"]
        self.assertEqual(chain, [("expression", t) for t in ("true", "item", "true", "item")])
        bound = edges(graph, at(graph, 10, "Call"), "condition")
        self.assertEqual(bound[0]["when"], "previous-comparison-passed")

    def test_calls_cycles_and_unknowns(self):
        graph = self.fixture("""from .helpers import emit
def ping(): return pong()
def pong(): return ping()
@mcp.tool()
def fixture(emit):
    return emit(pong())
""")
        loop = reach(graph, "py:app.ping")
        self.assertIn("py:app.pong", loop)
        self.assertIn("tool:fixture", consumers(graph, seeds=["py:app.ping"]))
        active = reach(graph, "py:app.fixture")
        self.assertNotIn("py:helpers.emit", active)
        self.assertTrue(any(edges(graph, k, "unknown") for k in active))

    def test_straight_line_binding(self):
        graph = self.fixture("""@mcp.tool()
def fixture(value):
    value = value + 1
    value += 1
    return value
""")
        for line, kind in [(3, "Assign"), (4, "AugAssign")]:
            assignment = at(graph, line, kind)
            for e in graph[assignment]["edges"]:
                self.assertNotIn(assignment, reach(graph, e["target"]))

    def test_population_drift(self):
        with self.assertRaises(ValueError):
            self.fixture("def removed(): pass")

    def test_repair_and_projection(self):
        body = """def limit(): return 1
def check(): return limit()
@mcp.tool()
def fixture(): return check()
"""
        before = self.fixture(body)
        after = self.fixture(body.replace("return 1", "return 2"))
        self.assertEqual({k: v["edges"] for k, v in before.items()}, {k: v["edges"] for k, v in after.items()})
        stale = consumers(before, after, seeds=[at(before, 1, "Constant")])
        self.assertIn("tool:fixture", stale)
        self.assertTrue(all(e["target"] != at(before, 1, "Constant") for e in before["tool:fixture"]["edges"]))
        self.assertEqual(before | {k: after[k] for k in stale}, after)
        removed = self.fixture(body.replace("return limit()", "return 7"))
        self.assertNotIn("tool:fixture", consumers(removed, seeds=["py:app.limit"]))
        self.assertIn("tool:fixture", consumers(before, removed, seeds=["py:app.limit"]))

        extra = self.fixture('@mcp.tool()\ndef hidden(): return "test-private"\n' + body, ("hidden", "fixture"))
        visible = reach(before, "tool:fixture")
        projected = project(before, visible)
        self.assertEqual(projected, project(extra, visible))
        for marker in ["py:app", "hidden", "test-private", "digest", "span", "source"]:
            self.assertNotIn(marker, json.dumps(projected))
        self.assertEqual(project(extra, set()), {})

    def test_actual_checkout(self):
        graph = build(ROOT)
        registry = json.loads((ROOT / "CascadeServer/config/surface.json").read_text())
        tools = {k for k in graph if k.startswith("tool:")}
        self.assertEqual(tools, {"tool:" + name for name in registry["tools"]})
        self.assertTrue(all(e["target"] in graph for r in graph.values() for e in r["edges"]))
        self.assertTrue(all(r["source"].startswith("CascadeServer/") and r["span"][0] <= r["span"][1]
                            and len(r["digest"]) == 64 for r in graph.values()))
        middleware = reach(graph, "py:app.RecordedMCP.call_tool")
        self.assertTrue({"py:present.gate", "py:trials.gate", "py:reviews.gate",
                         "py:usage.record", "py:app._with_leads"} <= middleware)
        self.assertTrue(all("py:app.RecordedMCP.call_tool" in {e["target"] for e in edges(graph, k, "middleware")}
                            for k in tools))
        self.assertNotIn("py:app._with_leads", reach(graph, "rest:commission_status"))
        self.assertIn("py:cascade_research_service.commission_status", reach(graph, "tool:commission_status"))
        self.assertIn("py:cascade_bank_service.open_", reach(graph, "tool:bank_open"))
        self.assertIn("py:structure_map.build", reach(graph, "generator:" + VERSION))
        for module in ("contracts", "guide"):
            if (ROOT / f"CascadeServer/gateway/cascade_gateway/{module}.py").is_file():
                self.assertIn("py:" + module, graph)


if __name__ == "__main__":
    unittest.main(verbosity=2)
