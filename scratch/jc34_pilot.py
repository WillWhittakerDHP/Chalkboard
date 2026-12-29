"""Scratch (JC-3.4, inventory #46 revision 5, productive-noise pilot): cases and item pools, by seed, from the served edition.
  cases SEED N           -> the N theorems and the words to search for each (nothing else is printed)
  build SEED N CONV      -> writes the packets to .work/pilot/SEED/ and the key to .work/pilot/key-SEED.json (neither is published); prints codes,
                            sizes and the key's sha256.  CONV: JSON {theorem: [names in the order an ordinary search gave them]}, or @ for .work/pilot/search.json
Each reading is one file CODE.json of three parts: 1 (the theorem and what it refers to; first judgment), 2 (the further declarations of
its arm; final answer) and 3 (five more of the same source, served only on request). Statements are shown to 600 characters.
Cases: research theorems, proved, 4-40 source lines, at least 2 statement references, resting on at least 8 declarations,
outside every top directory in which the room has named a declaration or a file (scratch/jc34_pilot_seen.json), one a directory.
aberrant: what the theorem rests on beyond its statement's support and its direct references, least shared first with the
proofs of the 20 theorems nearest in statement support (Jaccard), ties by seeded hash.
random: seeded theorems and definitions the theorem neither rests on nor is used by, statements of matched length."""
import hashlib
import json
import os
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402

CAP = 600


def h(*a):
    return hashlib.sha256(":".join(a).encode()).hexdigest()


def main():
    g = D.load(str(D.EDITION.resolve()))
    n, names = len(g.names), g.names
    at_name = {x: i for i, x in enumerate(names)}
    facts = {}
    for line in (D.EDITION.resolve() / "facts" / "facts.jsonl").read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        facts[r["name"]] = r
    all_bits, pos, _ = D.ancestry(g.view(D.layers("statement,body,proof"), False))
    st_adj = g.view(D.layers("statement"), False)
    st_bits, spos, _ = D.ancestry(st_adj)

    def show(i, home=None):
        r = facts.get(names[i], {})
        sig = r.get("sig") or ""
        out = {"name": names[i], "kind": g.rows[i].get("kind"), "tier": g.rows[i].get("tier"), "sig": sig[:CAP], "cut": len(sig) > CAP}
        if home is not None:
            out["home_rests_on_it"] = bool(all_bits[home] >> pos[i] & 1)
            out["it_rests_on_home"] = bool(all_bits[i] >> pos[home] & 1)
        return out
    keyfile = lambda seed: REPO / ".work" / "pilot" / f"key-{seed}.json"

    def item_text(k, it):
        return (f"Item {k}. `{it['name']}` ({it['kind']}) — the theorem rests on it: {'yes' if it['home_rests_on_it'] else 'no'}\n\n"
                + "\n".join("    " + x for x in it["sig"].splitlines()) + ("\n    …" if it["cut"] else "") + "\n")
    seed, want = sys.argv[2], int(sys.argv[3])
    seen = json.loads((REPO / "scratch" / "jc34_pilot_seen.json").read_text())
    top = lambda m: ".".join(m.split(".")[:2])
    shut = set()
    for t in seen:
        if t in at_name:
            shut.add(top(g.rows[at_name[t]].get("module") or ""))
        elif t.startswith("CascadeMemory/"):
            shut.add(top(t.replace("/", ".")))
    def refs(i):
        r = facts.get(names[i], {}).get("refs") or {}
        return [at_name[x] for k in ("statement", "proof") for x in r.get(k, []) if x in at_name and at_name[x] != i]
    elig = []
    for i in range(n):
        row, r = g.rows[i], facts.get(names[i], {})
        if row.get("tier") != "research" or row.get("kind") != "theorem" or r.get("established") != "proved":
            continue
        if top(row.get("module") or "") in shut or not (row.get("module") or "").startswith("CascadeMemory."):
            continue
        if not 4 <= (r.get("end", 0) - r.get("line", 0) + 1) <= 40 or not r.get("sig"):
            continue
        if len({x for x in (r.get("refs") or {}).get("statement", []) if x in at_name}) < 2 or bin(all_bits[i]).count("1") < 8:
            continue
        if not 3 <= len(set(refs(i))) <= 14 or names[i] in seen or names[i].startswith("_private."):
            continue
        elig.append(i)
    theorems = [i for i in range(n) if g.rows[i].get("kind") == "theorem" and st_bits[i]]
    cases, used = [], set()
    for i in sorted(elig, key=lambda i: h(seed, names[i])):
        if top(g.rows[i]["module"]) in used:
            continue
        ctx = sorted(set(refs(i)), key=lambda j: names[j])
        own = st_bits[i]
        sim = sorted(((bin(own & st_bits[y]).count("1") / bin(own | st_bits[y]).count("1"), names[y], y) for y in theorems if y != i),
                     key=lambda t: (-t[0], t[1]))[:20]
        twins = [y for _, _, y in sim]
        stm = {j for j in range(n) if own >> spos[j] & 1}
        pool = [j for j in range(n) if all_bits[i] >> pos[j] & 1 and j not in stm and j not in ctx and j != i and facts.get(names[j], {}).get("sig")
                and not names[j].startswith("_private.")]
        if len(pool) < 10:
            continue
        share = {j: sum(1 for y in twins if all_bits[y] >> pos[j] & 1) for j in pool}
        ab = sorted(pool, key=lambda j: (share[j], h(seed, names[i], names[j])))[:10]
        rnd = [j for j in sorted(range(n), key=lambda j: h(seed, "random", names[i], names[j]))
               if g.rows[j].get("kind") in ("theorem", "definition") and j != i and not all_bits[i] >> pos[j] & 1 and not all_bits[j] >> pos[i] & 1
               and not names[j].startswith("_private.") and facts.get(names[j], {}).get("sig")][:1500]
        r = facts[names[i]]
        cases.append({"home": show(i), "file": r["file"], "line": r["line"], "end": r["end"], "module": g.rows[i]["module"],
                      "rests_on": bin(all_bits[i]).count("1"), "statement_support": len(stm), "pool": len(pool),
                      "nearest_similarity": [round(sim[0][0], 3), round(sim[-1][0], 3)],
                      "context": [show(j, i) for j in ctx],
                      "aberrant": [{**show(j, i), "shared_with_twins": share[j]} for j in ab],
                      "random_pool": rnd})
        used.add(top(g.rows[i]["module"]))
        if len(cases) == want:
            break
    def words(name):
        out = []
        for part in name.split(".")[-2:]:
            for w in re.findall(r"[A-Za-z][a-z]+|[A-Z]+(?![a-z])", part.replace("_", " ")):
                if len(w) >= 3 and w.lower() not in out:
                    out.append(w.lower())
        return " ".join(out)
    if sys.argv[1] == "cases":
        print(json.dumps({"of": D.identity(g), "seed": seed, "eligible": len(elig), "directories_shut": sorted(x for x in shut if x.startswith("CascadeMemory.")),
                          "cases": [{"theorem": c["home"]["name"], "search": words(c["home"]["name"]), "refers_to": len(c["context"]),
                                     "rests_on": c["rests_on"], "statement_support": c["statement_support"], "lines": c["end"] - c["line"] + 1} for c in cases]}))
        return
    conv = json.loads((REPO / ".work" / "pilot" / "search.json").read_text())["results"] if sys.argv[4] == "@" else json.loads(sys.argv[4])
    salt = os.urandom(16).hex()
    out_dir = REPO / ".work" / "pilot" / seed
    out_dir.mkdir(parents=True, exist_ok=True)
    key = {"of": D.identity(g), "seed": seed, "salt": salt, "item_cap": CAP, "readings": {}}
    report = []
    size = lambda it: len(it["sig"])

    def matched(targets, pool, taken):
        """For each target, the first seeded candidate of its kind whose shown statement is within a quarter of its length."""
        out = []
        for t in targets:
            pick = next((x for x in pool if x["name"] not in taken and (x["kind"] == t["kind"] or t["kind"] not in ("theorem", "definition"))
                         and 0.75 * size(t) <= size(x) <= 1.25 * size(t) + 20), None)
            pick = pick or next(x for x in pool if x["name"] not in taken)
            taken.add(pick["name"])
            out.append(pick)
        return out
    TASK1 = ("\n## What to do now (part 1 of 2)\n\nBefore anything else is shown to you, write down your first judgment. Is there one improvement to "
             "this theorem, or to the library around it, that you would be prepared to have checked? What counts: a hypothesis that is not needed; the "
             "same result already present under another name; a shorter derivation; a more general statement that the same proof gives; a counterexample "
             "to a natural strengthening; a statement that is missing and would connect things shown here. Having nothing to propose is a complete and "
             "acceptable answer, and so is saying you cannot tell. Two to five sentences; if you already have a proposal, give its exact Lean statement.\n")
    TASK2 = ("\n## What to do now (part 2 of 2)\n\nWrite your final answer in exactly these sections.\n\n"
             "ITEMS: one line for each numbered declaration above: its number, then `used` or `dismissed`, then why in at most fifteen words. Write `none shown` if there are none.\n"
             "FIRST USEFUL ITEM: the number of the first item that helped you, or `none`.\n"
             "CHANGED: did part 2 change your first judgment? `no`, or `yes:` and how.\n"
             "PROPOSAL: at most one. Its kind; the exact Lean statement you want checked; your argument or witness; which numbered items prompted it, or `none`. Or write `no proposal`.\n"
             "REQUEST: you may ask once for five more declarations. Say what you want to see (for example `more like item 3`), or `none`.\n"
             "DECISION: one of `check it` (you want the proposal checked), `stop` (nothing worth checking), `abstain` (you cannot tell).\n"
             "CONFIDENCE: low, medium or high, with one sentence.\n")
    for c in cases:
        home = at_name[c["home"]["name"]]
        inctx = {x["name"] for x in c["context"]}
        cv = [show(at_name[x], home) for x in conv[c["home"]["name"]]
              if x in at_name and x != c["home"]["name"] and x not in inctx and not x.startswith("_private.") and facts.get(x, {}).get("sig")]
        src = (REPO / c["file"]).read_text(encoding="utf-8").splitlines()[c["line"] - 1:c["end"]]
        short = c["home"]["name"].split(".")[-1]
        if len(cv) < 10 or not any(short in x for x in src[:3]):
            raise SystemExit(f"{c['home']['name']}: {len(cv)} search results usable; source lines name it: {any(short in x for x in src[:3])}")
        ab = c["aberrant"]
        pool = [show(j, home) for j in c["random_pool"]]
        taken = {x["name"] for x in cv + ab} | inctx
        rn = matched(cv[:5], pool, taken)
        rn_more = matched(cv[5:10], pool, taken)
        first = {x["name"] for x in cv[:5]}
        rest = [x for x in ab if x["name"] not in first]
        arms = {"context": ([], cv[:5]), "search5": (cv[:5], cv[5:10]), "aberrant5": (ab[:5], ab[5:10]), "random5": (rn, rn_more),
                "search10": (cv[:10], cv[10:15]), "search5+aberrant5": (cv[:5] + rest[:5], cv[5:8] + rest[5:7])}
        head = ("You are reading a small part of a library of formal mathematics written in Lean 4 on top of Mathlib. Everything you need is on "
                "this page.\n\n## The theorem\n\nAs Lean states it:\n\n" + "\n".join("    " + x for x in facts[c["home"]["name"]]["sig"].splitlines())
                + "\n\nAs written, with its proof:\n\n```lean\n" + "\n".join(src) + "\n```\n\n## What it refers to directly (statements only)\n\n"
                + "\n".join(f"- `{x['name']}` ({x['kind']})\n\n" + "\n".join("    " + y for y in x["sig"].splitlines()) + ("\n    …" if x["cut"] else "") + "\n" for x in c["context"]))
        for arm, (items, nxt) in arms.items():
            code = "R" + h(salt, c["home"]["name"], arm)[:6]
            items = sorted(items, key=lambda it: h(salt, code, it["name"]))
            nxt = sorted(nxt, key=lambda it: h(salt, code, "more", it["name"]))
            tag = lambda x: "search" if x in cv else "aberrant" if x in ab else "random"
            two = ("## Further declarations from the same library (statements only)\n\nFor each it is noted whether the theorem rests on it, directly or "
                   "through other declarations.\n\n" + "\n".join(item_text(k + 1, it) for k, it in enumerate(items))) if items else \
                  "## Further declarations\n\nNo further declarations are shown in this reading.\n"
            three = (("## Five more declarations\n\n" + "\n".join(item_text(len(items) + k + 1, it) for k, it in enumerate(nxt))
                      if nxt else "There are no further declarations to show.\n")
                     + "\nAdd a section `AFTER THE REQUEST` to your answer with the same seven headings, changed or unchanged.\n")
            (out_dir / f"{code}.json").write_text(json.dumps({"1": head + TASK1, "2": two + TASK2, "3": three}, ensure_ascii=False), encoding="utf-8")
            key["readings"][code] = {"theorem": c["home"]["name"], "arm": arm,
                                     "items": [{"n": k + 1, "name": it["name"], "source": tag(it), "kind": it["kind"], "characters": size(it), "cut": it["cut"]} for k, it in enumerate(items)],
                                     "more": [{"n": len(items) + k + 1, "name": it["name"], "source": tag(it), "kind": it["kind"], "characters": size(it)} for k, it in enumerate(nxt)],
                                     "part1_characters": len(head + TASK1), "part2_characters": len(two + TASK2),
                                     "added_characters": sum(size(it) for it in items), "more_characters": sum(size(it) for it in nxt)}
            report.append([code, len(head + TASK1), len(two + TASK2), len(items)])
    kf = keyfile(seed)
    text = json.dumps(key, ensure_ascii=False, sort_keys=True)
    kf.write_text(text, encoding="utf-8")
    print(json.dumps({"of": D.identity(g), "seed": seed, "key_sha256": hashlib.sha256(text.encode()).hexdigest(),
                      "readings": sorted(report), "written_to": str(out_dir.relative_to(REPO))}))


if __name__ == "__main__":
    main()
