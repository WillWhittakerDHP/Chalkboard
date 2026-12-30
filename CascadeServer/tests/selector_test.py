"""Synthetic informed controls, no readers or live services. Run with python3."""
import math
import sys
import unittest
from itertools import combinations
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import selector as S  # noqa: E402

HAND = "alpha_use"
TOOLS = (HAND, "alpha_pair", "alpha_guess", "other_path")
GRAPH = {
    HAND: ["a", "b", "c", "q", "x"], "alpha_pair": ["x", "q"],
    "alpha_guess": ["z"], "other_path": ["u", "v", "w"],
    **{k: ["r"] for k in "abcuvw"}, **{k: [] for k in "rqxz"},
}
PRIMES = dict(zip(sorted(GRAPH), (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43), strict=True))


def build(graph=GRAPH, tools=TOOLS, **kwargs):
    tools = tuple(tools)
    kwargs.setdefault("policy", {k: [] for k in tools})
    kwargs.setdefault("barred", ())
    kwargs.setdefault("incomplete", ())
    kwargs.setdefault("prime_of", PRIMES.__getitem__)
    return S.build(graph, {k: f"cue {k}" for k in tools}, **kwargs)


def ids(result):
    return [r["id"] for r in result["items"]]


class Controls(unittest.TestCase):
    def test_views_disagree_and_self_is_removed(self):
        index = build()
        control = index.controls(HAND)
        rank, score = control["rank"], control["scores"]
        self.assertEqual(score["adjacency"]["other_path"], 0)
        self.assertEqual(score["overlap"]["other_path"], 1)
        self.assertEqual(score["paths"]["other_path"], 3)
        self.assertEqual(score["score"]["other_path"], 2)
        self.assertEqual(score["rarity"]["alpha_pair"], 2 * math.log(4/2))
        self.assertEqual(score["weighted"]["other_path"], 3 * math.log(4/2))
        self.assertEqual(rank["family"][0], "alpha_guess")
        self.assertEqual(rank["rarity"][0], "alpha_pair")
        self.assertEqual(rank["weighted"][0], "other_path")
        self.assertEqual(rank["overlap"][0], "alpha_pair")
        self.assertEqual(rank["paths"][0], "other_path")
        self.assertEqual(index.strict[HAND]["r"], 3)
        self.assertNotIn(HAND, index.strict[HAND])
        # An adjacency-only control misses the three routes.
        self.assertEqual(rank["adjacency"][0], "alpha_pair")
        self.assertEqual(len(set(index.primes.values())), len(GRAPH))
        for tool in TOOLS:
            for primes, bits in ((index.primes, index.bits), (index.shuffled, index.shuffled_bits)):
                product = math.prod(primes[k] ** n for k, n in index.strict[tool].items())
                self.assertEqual(bits[tool], [(product >> i) & 1 for i in range(16)])

    def test_prime_and_tie_controls(self):
        base = build()
        self.assertEqual(base, build(dict(reversed(list(GRAPH.items()))), reversed(TOOLS)))
        self.assertEqual(base, build(GRAPH | {HAND: [*GRAPH[HAND], "a"]}))
        other = build(seed=7)
        self.assertNotEqual(base.shuffled_bits, other.shuffled_bits)
        self.assertEqual(base.bits, other.bits)
        a, b = base.controls(HAND), other.controls(HAND)
        for view in a["rank"].keys() - {"shuffled"}:
            self.assertEqual(a["rank"][view], b["rank"][view])
        self.assertEqual(base.controls(HAND, tie_seed=12), base.controls(HAND, tie_seed=12))
        orders = [base.controls(HAND, tie_seed=i)["rank"] for i in range(20)]
        self.assertEqual({r["family"][0] for r in orders}, {"alpha_pair", "alpha_guess"})
        self.assertEqual({r["weighted"][0] for r in orders}, {"other_path"})
        with self.assertRaises(ValueError):
            build(prime_of=lambda _: 3)
        with patch.object(S.I, "forward", return_value={}), self.assertRaises(ValueError):
            build()

    def test_score_collision_and_no_self_digit(self):
        # A strict path reading separates a reconvergence from four leaves
        # with the same total. Conversely two roots have no strict distinction.
        graph = {"a": ["x", "y"], "b": ["u", "z", "r", "v"], "c": [], "d": [],
                 "x": ["u"], "y": ["u"], "u": [], "z": [], "r": [], "v": []}
        primes = dict(zip(sorted(graph), (2, 3, 5, 7, 11, 13, 17, 19, 23, 29), strict=True))
        index = build(graph, "abcd", prime_of=primes.get)
        self.assertEqual(index.controls("a")["scores"]["score"]["b"], 0)
        self.assertNotEqual(index.strict["a"], index.strict["b"])
        self.assertEqual(index.bits["c"], index.bits["d"])
        self.assertEqual(index.controls("c")["scores"]["digits"]["d"], 16)
        self.assertEqual(index.offer("c")["state"], "abstain")

    def test_policy_first_and_invisible_edits(self):
        policy = dict.fromkeys(TOOLS, ())
        policy.update(hidden=["blocked"], alias=["hidden"], blocked=[], partial=["absent"],
                      uncertain=["incomplete"], incomplete=[])
        private = ("hidden", "alias", "uncertain", "partial", "unlisted")
        for edited in ([], ["r", HAND, "x", "q"]):
            graph = GRAPH | dict.fromkeys(private, edited)
            index = build(graph, (*TOOLS, *private), policy=policy, barred={"blocked"}, incomplete={"incomplete"})
            self.assertEqual(index, build())
            self.assertIsNone(index.controls("alias"))
            self.assertEqual(index.offer("alias"), index.offer("no such tool"))
        # The hidden mandatory edge exists only on the complete policy plane.
        policy[HAND] = ["alias"]
        self.assertNotIn(HAND, build(policy=policy, barred={"blocked"}).cues)

    def test_missing_rows_and_cycles_do_not_become_roots(self):
        for index in (build(dropped={"q"}), build(GRAPH | {"q": ["missing"]}), build(GRAPH | {"q": ["q"]})):
            ctrl = index.controls("alpha_guess")
            self.assertCountEqual(ctrl["unknown"], [HAND, "alpha_pair"])
            self.assertEqual(ctrl["rank"]["overlap"], ["other_path"])
            self.assertEqual(index.controls(HAND)["rank"]["weighted"], [])
            self.assertEqual(index.rarity["r"], math.log(2/1))
            self.assertEqual(index.offer(HAND)["items"][0]["view"], "family")
            self.assertFalse(index.offer(HAND)["anchor_row_known"])
            self.assertEqual(index.offer(HAND, stage="disagreement")["items"], [])

    def test_query_corruption(self):
        # Deleting a true coordinate gives false certainty with exact matching.
        rows = {"a": {"x": 1, "y": 2}, "b": {"x": 1}, "c": {"x": 2}}
        self.assertEqual(S.recover(rows, {"x": 1}), ["b"])
        self.assertEqual(S.recover(rows, {"x": 1}, omissions=1), ["a", "b"])
        self.assertEqual(S.recover(rows, {"x": 1, "y": None}), ["a", "b"])
        self.assertEqual(S.recover(rows, {"x": 1, "z": 1}, omissions=1), [])
        self.assertEqual(S.recover(rows, {"x": 1, "z": 1}, extras=1), ["b"])
        self.assertEqual(S.recover(rows, {"x": 1, "y": 1}, omissions=1, extras=1), ["b"])
        strict = build().strict
        for k, row in strict.items():
            for n in range(1, min(len(row), 2) + 1):
                for lost in combinations(row, n):
                    seen = {p: v for p, v in row.items() if p not in lost}
                    self.assertNotIn(k, S.recover(strict, seen, omissions=n-1))
                    self.assertIn(k, S.recover(strict, seen, omissions=n))

    def test_corruption_controls(self):
        # Every single-coordinate deletion in this six-tool graph. The 4-bit
        # cutoff is exploratory. No equivalence to historical case results.
        graph = {"a": ["x", "y"], "b": ["x", "y", "u"], "c": ["x", "u"], "d": ["x"],
                 "e": ["v"], "f": ["v", "p"], "x": ["u"], "y": ["u"], "u": [], "v": [], "p": []}
        primes = dict(zip(sorted(graph), (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31), strict=True))
        index = build(graph, "abcdef", prime_of=primes.__getitem__)
        rows = index.strict
        sets = {k: dict.fromkeys(row, 1) for k, row in rows.items()}

        def cell(query, labels, bits, cap):
            digits = S.I.address(query, labels, 2, cap)
            return [k for k in rows if bits[k][:cap] == digits]

        def evaluate(match):
            retained = exposed = wrong_singletons = 0
            for k, row in rows.items():
                for p in row:
                    hits = match({u: v for u, v in row.items() if u != p}, p)
                    retained += k in hits
                    exposed += len(hits)
                    wrong_singletons += len(hits) == 1 and k not in hits
            return retained, exposed, wrong_singletons

        self.assertEqual(evaluate(lambda q, _: S.recover(rows, q)), (0, 2, 2))
        self.assertEqual(evaluate(lambda q, _: S.recover(rows, q, omissions=1)), (13, 19, 0))
        self.assertEqual(evaluate(lambda q, p: S.recover(rows, q | {p: None})), (13, 19, 0))
        self.assertEqual(evaluate(lambda q, _: S.recover(sets, dict.fromkeys(q, 1), omissions=1)), (13, 28, 0))
        self.assertEqual(evaluate(lambda q, _: cell(q, index.primes, index.bits, 4)), (1, 10, 4))
        self.assertEqual(evaluate(lambda q, _: cell(q, index.shuffled, index.shuffled_bits, 4)), (4, 13, 1))
        self.assertEqual(evaluate(lambda q, _: cell(q, index.primes, index.bits, 16)), (0, 2, 2))


class Stages(unittest.TestCase):
    def test_separate_stages_and_no_memory(self):
        index = build()
        first = index.offer(HAND, budget=8)
        self.assertEqual(ids(first), ["other_path"])
        self.assertEqual(first["items"][0]["cue"], "cue other_path")
        self.assertEqual(ids(index.offer(HAND, stage="consensus", shown=ids(first))), ["alpha_pair"])
        different = index.offer(HAND, stage="disagreement", shown=ids(first))
        self.assertEqual(ids(different), ["alpha_guess"])
        self.assertEqual(different["items"][0]["view"], "disagreement")
        self.assertEqual(different, index.offer(HAND, unsettled=True, shown=ids(first)))
        self.assertEqual(index.offer(HAND, dismissed=ids(first))["items"][0]["id"], "alpha_pair")
        self.assertEqual(first, index.offer(HAND, budget=8))
        self.assertEqual(ids(index.offer("alpha_pair")), ["alpha_guess"])

    def test_caps_abstention_and_stop(self):
        tools = [f"test_{i}" for i in range(6)] + ["else"]
        graph = {k: ["r"] for k in tools[:-1]} | {"r": [], "else": []}
        primes = dict(zip(sorted(graph), [3, 5, 7, 11, 13, 17, 19, 23], strict=True))
        index = build(graph, tools, prime_of=primes.get)
        for stage in ("consensus", "disagreement"):
            if stage == "disagreement":
                index = build({k: [] for k in tools}, tools, prime_of=primes.get)
            self.assertEqual(len(ids(index.offer(tools[0], budget=8, stage=stage))), 3)
            limited = index.offer(tools[0], budget=2, stage=stage)
            self.assertEqual(limited["state"], "budget spent")
            self.assertEqual(limited["omitted_in_stage"], 3)
        self.assertEqual(index.offer(tools[0], budget=0)["items"], [])
        self.assertEqual(index.offer(tools[0], budget=0)["state"], "budget spent")
        self.assertEqual(index.offer(tools[0], dismissed=tools)["state"], "abstain")
        self.assertEqual(index.offer("else")["state"], "abstain")
        self.assertEqual(index.offer(tools[0], verified_settled=True)["state"], "verified settlement reported")

    def test_witnesses_and_links(self):
        index = build(barred={"alpha_guess"})
        args = dict(stage="alternative", budget=4, need="check", witnesses={
            "check": [("other_path", []), ("alpha_guess", []), ("alpha_pair", ["alpha_guess"]),
                      ("alpha_pair", [HAND])], "other need": [(HAND, [])]})
        self.assertEqual(index.offer(HAND, **args)["state"], "abstain")
        alt = index.offer(HAND, failed=["other_path"], **args)
        self.assertEqual(ids(alt), ["alpha_pair"])
        self.assertEqual(alt["items"][0]["requires"], [HAND])
        self.assertNotIn("alpha_guess", str(alt))
        self.assertEqual(index.offer(HAND, failed=["other_path"], dismissed=["alpha_pair"], **args)["items"], [])
        readings = {"role:reader": {"tools": [HAND]}, "unrelated": {"tools": ["other_path"]},
                    "review": {"tools": [HAND], "open": True}}
        links = index.offer(HAND, stage="specialist", readings=readings, budget=4)
        self.assertEqual(ids(links), ["role:reader", "ask the lead"])
        self.assertEqual(index.offer(HAND, stage="procedure", readings=readings)["items"],
                         [{"id": "review", "open": True}])


if __name__ == "__main__":
    unittest.main(verbosity=2)
