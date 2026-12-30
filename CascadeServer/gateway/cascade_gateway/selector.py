"""Offline, disposable comparisons on a single authorized edition and assignment.

Never installed as a guide ranking. No credentials, dispatch, persistence or reader
history. The caller supplies independently authorized structural edges, cue lines,
readings and feasible witness families. A structural match conveys no permission,
necessity or evidence that the tools settle the same question.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from math import fsum, log
from random import Random

from . import map_index as I


def build(parents, contracts, *, policy, barred, incomplete, prime_of,
          dropped=(), seed=595, digits=16):
    """Apply complete private mandatory dependency policy BEFORE making visible rows.

    Keys are stable IDs. Contracts maps each candidate ID to one authorized cue.
    Parents is the separate authorized scoring plane (distinct direct targets).
    Mark known losses in that plane with dropped, independently of policy gaps
    (incomplete). prime_of is the edition's verified name-to-prime function.
    """
    if type(seed) is not int or type(digits) is not int or not 1 <= digits <= 64:
        raise ValueError("choose an integer shuffle seed and 1 to 64 binary digits")
    barred, incomplete = set(barred), set(incomplete)
    allowed = I.exclusions(policy, barred, incomplete)
    cues = {k: contracts[k] for k in sorted(contracts) if allowed.get(k) == "eligible"}
    # Never let an excluded tool become a feature. Other structural units may
    # live solely in the authorized plane. An absent target isn't a root.
    excluded = barred | incomplete | (contracts.keys() - cues.keys())
    excluded.update(k for k, state in allowed.items() if state != "eligible")
    loss = set(dropped)
    graph = {k: set(pp) - excluded for k, pp in parents.items()
             if k not in excluded and k not in loss and pp is not None}
    reached = I.closure(cues, graph)
    graph = {k: graph[k] for k in sorted(graph.keys() & reached)}
    raw = I.rows(graph)
    exact, direct = {}, {}
    for k in cues:
        row = raw.get(k)
        forward = I.forward(k, graph)
        if (forward != (row and row["exponents"])
                or (row is not None and row["score"] != sum(forward.values()) - 1)):
            raise ValueError("unverified route counts")
        if row is not None:
            exact[k] = {p: count for p, count in row["exponents"].items() if p != k}
            direct[k] = graph[k]

    # Estimate prevalence only on verified strict rows. Unknown rows never
    # enter the numerator or denominator as evidence of absence.
    frequency = Counter(p for row in exact.values() for p in row)
    rarity = {p: log(len(exact) / count) for p, count in frequency.items()}
    names = frequency.keys() | exact.keys()
    labels = I.labels(names, prime_of)
    shuffled = I.labels(names, labels.__getitem__, shuffle=seed)

    def binary(primes):
        # Register the observation base separately if 2 isn't a unit label.
        axes = primes if 2 in primes.values() else {**primes, None: 2}
        return {k: I.address(row, axes, 2, digits) for k, row in exact.items()}

    return Index(cues, direct, exact, rarity, labels, shuffled, binary(labels), binary(shuffled), seed)


def _family(name):
    return name.removeprefix("tool:").partition("_")[0]


@dataclass
class Index:
    cues: dict
    direct: dict
    strict: dict
    rarity: dict
    primes: dict
    shuffled: dict
    bits: dict
    shuffled_bits: dict
    seed: int

    def controls(self, anchor, *, tie_seed=None):
        """Independent informed controls. Each ordering includes ties at zero.
        S is absolute distance. All other measures prefer larger values.
        Adjacency counts common direct targets. Digits compare strict F at
        base 2 with a cap. A full-length tie is only a prefix match.
        Undefined pairs enter only the name control. A seed changes tie order
        identically across views, independently of the prime shuffle.
        """
        if anchor not in self.cues:
            return None
        scores = {v: {} for v in ("family", "adjacency", "overlap", "paths", "rarity",
                                  "weighted", "score", "digits", "shuffled")}
        order = sorted(self.cues.keys() - {anchor})
        if tie_seed is not None:
            Random(tie_seed).shuffle(order)
        for k in order:
            scores["family"][k] = int(_family(anchor) == _family(k))
            if anchor not in self.strict or k not in self.strict:
                continue
            x, y = self.strict[anchor], self.strict[k]
            common = x.keys() & y.keys()
            minimum = {p: min(x[p], y[p]) for p in common}
            scores["adjacency"][k] = len(self.direct[anchor] & self.direct[k])
            scores["overlap"][k] = len(common)
            scores["paths"][k] = sum(minimum.values())
            scores["rarity"][k] = fsum(self.rarity[p] for p in common)
            scores["weighted"][k] = fsum(self.rarity[p] * minimum[p] for p in common)
            scores["score"][k] = abs(sum(x.values()) - sum(y.values()))
            for name, bits in (("digits", self.bits), ("shuffled", self.shuffled_bits)):
                scores[name][k] = I.prefix(bits[anchor], bits[k])
        rank = {v: sorted(values, key=values.get, reverse=v != "score") for v, values in scores.items()}
        return {"rank": rank, "scores": scores, "unknown": sorted(self.cues.keys() - self.strict.keys())}

    def offer(self, anchor, *, stage="first", budget=1, shown=(), dismissed=(), failed=(),
              verified_settled=False, unsettled=False, near=10, small=5, readings=None,
              need=None, witnesses=None):
        """One caller-requested stage. Budget is remaining item count, supplied
        with earlier offers and reports by the caller. An explicit disagreement
        request or a reported unsettled offer is required. Alternatives take
        prechecked {need: [(tool, joint requirements), ...]} in witness order.
        Supply failed only for routes reported barred or failed for this need.
        Readings is an authorized mapping, with role:* entries for specialists.
        Experimental cutoffs count inclusive units (small) and positive matches
        per view (near). Name-only fallback remains available for unknown rows.
        """
        if any(type(n) is not int or n < 0 for n in (budget, near, small)):
            raise ValueError("expected nonnegative integer limits")
        if verified_settled:
            return {"state": "verified settlement reported", "items": []}
        if anchor not in self.cues:
            return {"state": "abstain", "items": []}
        if unsettled and stage == "first":
            stage = "disagreement"
        failed = set(failed)
        rejected = set(dismissed) | failed
        skipped = set(shown) | rejected
        items = []
        cap = budget

        def add(k, **detail):
            if k not in skipped:
                items.append({"id": k, **detail})

        if stage == "alternative":
            if failed and need is not None:
                for k, required in (witnesses or {}).get(need, ()):
                    required = tuple(required)
                    if k in self.cues and set(required) <= self.cues.keys() and rejected.isdisjoint(required):
                        add(k, cue=self.cues[k], requires=list(required))
        elif stage in ("specialist", "procedure"):
            for k, row in sorted((readings or {}).items()):
                if k.startswith("role:") != (stage == "specialist"):
                    continue
                if anchor in row.get("tools", ()) or anchor.removeprefix("tool:") in row.get("tools", ()):
                    add(k, open=row.get("open", bool(row.get("unavailable") or row.get("holds"))))
            if stage == "specialist":
                add("ask the lead")
        elif stage in ("first", "consensus", "disagreement"):
            controls = self.controls(anchor)
            rank, scores = controls["rank"], controls["scores"]

            def positive(view):
                return [k for k in rank[view] if scores[view][k] > 0]

            if stage == "first":
                sparse = anchor not in self.strict or len(self.strict[anchor]) + 1 <= small
                view = "family" if sparse else "weighted"
                for k in positive(view):
                    add(k, cue=self.cues[k], view=view)
                cap = min(cap, 1)
            else:
                names, rare = positive("family")[:near], positive("rarity")[:near]
                cap = min(cap, 3)
                if stage == "consensus":
                    for k in rare:
                        if k in names:
                            add(k, cue=self.cues[k], view="consensus")
                else:
                    for view, left, right in (("rarity", rare, names), ("family", names, rare)):
                        for k in left:
                            # Absence of structural evidence is not disagreement.
                            if k not in right and k in scores["rarity"]:
                                add(k, cue=self.cues[k], view="disagreement", only=view)
        else:
            raise ValueError("unknown selector stage")
        offered = items[:cap]
        state = "offered" if items else "abstain"
        if len(offered) == budget:
            state = "budget spent"
        return {"state": state, "stage": stage, "items": offered,
                "omitted_in_stage": len(items) - len(offered), "anchor_row_known": anchor in self.strict}


def recover(rows, observed, *, omissions=0, extras=0):
    """Synthetic corruption control on known eligible strict rows. None means
    unobserved. An absent key claims zero. Allow bounded missing or spurious
    coordinates separately, never a changed positive multiplicity.
    """
    result = []
    for k, row in rows.items():
        missing = extra = 0
        for p in row.keys() | observed.keys():
            a, b = row.get(p, 0), observed.get(p, 0)
            if b is None or a == b:
                continue
            if a and b:
                break
            missing += bool(a)
            extra += bool(b)
        else:
            if missing <= omissions and extra <= extras:
                result.append(k)
    return sorted(result)
