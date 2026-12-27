#!/usr/bin/env python3
"""What a conclusion could rest on instead, which directions are missing, and what would follow if an open statement were settled.

    premises.py sets NAME                    every theorem that reaches NAME's conclusion, or one it is an instance of: each a set of
                                             premises needed together there; the sets are alternatives to each other
    premises.py vary NAME … [--using LEMMA …] [--file F.lean] [--seconds N]        in Lean: which premises this proof does not use; NAME with one premise
                                             left out; each converse; and whether the premises contradict each other.  Each is offered to general automation, both ways
    premises.py settle WANTED --as proved|refuted        what an open statement's settlement would give, and what else each result still needs

`sets` compares statements as they are written (nothing is unfolded): it misses a set stated in other words.  Parts of proofs that
reach one conclusion from different premises are `reasoning.py leads --kind same_goal`.

`vary` compiles the module of NAME and what it imports.  Each variant is a statement Lean built, not text:

    proved     automation closed it and Lean's kernel accepted the proof: the variant holds
    refuted    Lean accepted a proof of its negation, found by automation or from a small `counterexample` (numbers, truth values,
               small types): the variant is false, so with a premise left out that premise is needed for this statement as it stands
    open       neither.  This says how far this automation goes, and nothing about the mathematics

`--using` offers the automation lemmas of yours as well; the answer lists them, because what they add was your idea and not the program's.

Read `contradictory` first.  Where it is proved, no case meets the premises: the theorem says nothing, every bound follows from them,
and leaving out one premise at a time still makes each look needed.  Where it is refuted, some case meets them all.

`settle` separates what a settlement of either sign gives outright (`now without it`), what still waits on other open statements
(`joint`), and what it settles itself.  It reads relations that Lean decided (facts.py); a result that holds under a hypothesis
stays conditional on it.  Nothing here settles anything.

For an open statement's consumers with both directions stated see `reasoning.py route`; for the fields of an assumed structure
that a proof uses, `reasoning.py premises`; to test that a new route recovers an old result, `reasoning.py recovers`."""
import argparse
import collections
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402
import dependencies as D  # noqa: E402

SCHEMA = "CASCADE-PREMISES-1"
RANK = {"proved": 0, "refuted": 1, "open": 2}


def edition(where=None):
    home = pathlib.Path(where) if where else D.EDITION
    if not (home / "population" / "structure.jsonl").is_file():
        raise D.Refused("no served edition with statement trees here")
    return home.resolve()


def rows_of(home):
    with (home / "facts" / "facts.jsonl").open(encoding="utf-8") as fh:
        return {r["name"]: r for r in map(json.loads, fh)}


def structure():
    sys.path.insert(0, str(tree.REPO / "CascadeServer/gateway"))
    from cascade_gateway import structure as ST
    return ST


def sets(name, home, limit=60):
    ST, F = structure(), rows_of(home)
    if name not in F:
        ends = sorted(n for n in F if n.endswith("." + name))
        if len(ends) != 1:
            raise D.Refused(f"no one declaration {name}: {ends[:8]}")
        name = ends[0]
    trees = {}
    with (home / "population" / "structure.jsonl").open(encoding="utf-8") as fh:
        for x in fh:
            r = json.loads(x)
            if r["kind"] == "theorem" and r["name"] in F and "…" not in x:
                trees[r["name"]] = r["stree"]
    if name not in trees:
        raise D.Refused(f"{name} is not a theorem of the research corpus with a whole statement tree here (the adopted release's are not in an edition)")
    sys.setrecursionlimit(100000)
    me = ST.Stmt(name, trees[name])
    found, tried = [], 0
    for n, t in trees.items():
        s = ST.Stmt(n, t)
        if n == name or s.head != me.head:
            continue
        tried += 1
        way = None
        if ST.match(s.concl, me.concl, {}, set(range(s.nb))):
            way = "reaches this conclusion, or one it is an instance of"
        elif ST.match(me.concl, s.concl, {}, set(range(me.nb))):
            way = "reaches a special case of this conclusion"
        if way:
            found.append((n, way, s))

    def premises(n, s):
        flags = [b[1] for b in F[n]["binders"]]
        return [ST.show(ty) if not isinstance(ty, tuple) or ty else str(ty) for (_, ty), p in zip(s.binders, flags) if p]
    mine = premises(name, me)
    out = [{"name": n, "how": way, "premises": premises(n, s), "needs_nothing": not premises(n, s), "established": F[n]["established"],
            "uses_this_one": name in F[n]["refs"]["statement"] + F[n]["refs"]["proof"],
            "used_by_this_one": n in F[name]["refs"]["statement"] + F[name]["refs"]["proof"]} for n, way, s in found]
    out.sort(key=lambda r: (r["how"], len(r["premises"]), r["name"]))
    return {"name": name, "sig": F[name].get("sig"), "premises": mine, "alternatives": out[:limit], "count": len(out),
            "searched": {"theorems": len(trees), "with_this_head": tried, "not_searched": "the adopted release's theorems, and parts of proofs"},
            "means": "each list is needed together by that theorem as stated. A route that uses this theorem is no alternative to it"}


# -- in Lean

LEAN = r'''
open Lean Meta Elab Term Tactic

namespace PremisesProbe

/-- The general tactics, with the definitions of this library that the statement names open to them. -/
def tactics (ty : Expr) : TermElabM Syntax := do
  let env ← getEnv
  let mine := ty.getUsedConstants.filter fun n =>
    !n.hasMacroScopes && !isPrivateName n && (env.find? n matches some (.defnInfo _)) && !isInstanceCore env n &&
    match env.getModuleIdxFor? n with
    | some i => ROOTS.contains env.header.moduleNames[i.toNat]!.getRoot
    | none => false
  let named := ", ".intercalate ((mine ++ (USING : Array Name)).toList.map toString)
  let more := if named.isEmpty then "| simp_all" else s!"| grind [{named}] | simp_all [{named}]"
  match Parser.runParserCategory env `tactic s!"first | omega | grind {more} | aesop | exact?" with
  | .ok stx => return stx
  | .error e => throwError e

/-- A proof of the closed statement by the tactic, within the budget, with nothing else in view: the caller stands under the premises
of the theorem, and a variant without one of them must not find it.  What the tactic added to the environment stays where it
succeeds: its proof may name auxiliary lemmas. -/
def attempt (ty : Expr) (tac : Syntax) (beats : Nat) : TermElabM (Option Expr) := do
  let s ← saveState
  let r ← tryCatchRuntimeEx (withLCtx {} {} do
      withTheReader Core.Context (fun c => { c with maxHeartbeats := beats * 1000 }) <| withCurrHeartbeats do
        let m ← mkFreshExprSyntheticOpaqueMVar ty
        let gs ← Tactic.run m.mvarId! (evalTactic tac)
        unless gs.isEmpty do return none
        let v ← instantiateMVars m
        return if v.hasExprMVar || v.hasLevelMVar || v.hasFVar || v.hasSorry then none else some v)
    (fun _ => pure none)
  if r.isNone then s.restore
  return r

/-- Whether Lean's kernel accepts `v` as a proof of `ty`, with standard axioms only (a lemma it names may hide a `sorry`).
Under the `lean` command `addDecl` checks in the background and reports nothing here, so the kernel is called itself. -/
def accepted (ty v : Expr) (lps : List Name) : TermElabM Bool := do
  let env ← getEnv
  let name := `PremisesProbe.found
  let ok ← match env.addDeclCore 0 100000 (.thmDecl { name, levelParams := lps, type := ty, value := v }) none with
    | .ok env' =>
      setEnv env'
      let axs ← collectAxioms name
      pure (axs.all fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a)
    | .error _ => pure false
  setEnv env
  return ok

def close (ty : Expr) (lps : List Name) (beats : Nat) : TermElabM Bool := do
  match ← attempt ty (← tactics ty) beats with
  | some v => accepted ty v lps
  | none => return false

/-- Small values to try for a variable: numbers, truth values, propositions, small types. -/
def small (d : Expr) (bi : BinderInfo) : TermElabM (Array Expr) := do
  let num (t : Expr) (k : Nat) : TermElabM Expr := mkNumeral t k
  if bi.isInstImplicit then
    return match ← trySynthInstance d with | .some i => #[i] | _ => #[]
  match ← whnfR d with
  | .const ``Nat _ => (#[0, 1, 2, 3] : Array Nat).mapM (num d)
  | .const ``Int _ => return (← (#[0, 1, 2] : Array Nat).mapM (num d)).push (← mkAppM ``Neg.neg #[← num d 1])
  | .const ``Bool _ => return #[mkConst ``false, mkConst ``true]
  | .sort .zero => return #[mkConst ``False, mkConst ``True]
  | .sort (.succ .zero) => return #[mkConst ``Unit, mkConst ``Bool]
  | _ => return #[]

/-- A proof that a statement about all values fails at some small ones, with those values. -/
partial def counterexample (ty : Expr) (vals : Array String) (fuel : IO.Ref Nat) (tac : Syntax) (beats : Nat) :
    TermElabM (Option (Expr × Array String)) := do
  if let .forallE _ d b bi := ty then
    let cs ← small d bi
    unless cs.isEmpty do
      for c in cs do
        if (← fuel.get) == 0 then return none
        let shown := toString (← ppExpr c)
        if let some (p, vs) ← counterexample (b.instantiate1 c) (if bi.isInstImplicit then vals else vals.push shown) fuel tac beats then
          return some (← withLocalDeclD `H ty fun H => do mkLambdaFVars #[H] (mkApp p (mkApp H c)), vs)
      return none
  if vals.isEmpty then return none
  fuel.modify (· - 1)
  return (← attempt (mkNot ty) tac beats).map (·, vals)

def said (e : Expr) : MetaM String := return toString (← ppExpr e)

def variant (kind : String) (about : Json) (ty : Expr) (lps : List Name) (beats : Nat) : TermElabM Json := do
  let env ← getEnv
  let ok ← isTypeCorrect ty
  let mut state := "open"
  let mut more : List (String × Json) := []
  if !ok then state := "ill formed"
  else if ← close ty lps beats then state := "proved"
  else if ← close (mkNot ty) lps beats then state := "refuted"
  else
    let .ok tac := Parser.runParserCategory (← getEnv) `tactic "first | decide | omega | simp | grind | aesop" | throwError "tactic"
    if let some (p, vs) ← counterexample ty #[] (← IO.mkRef 64) tac (beats / 16 + 1) then
      if ← accepted (mkNot ty) p lps then
        state := "refuted"
        more := [("counterexample", toJson vs)]
  setEnv env
  return Json.mkObj ([("variant", Json.str kind), ("about", about), ("statement", ← said ty), ("state", state)] ++ more)

def probe (n : Name) (beats : Nat) : TermElabM Unit := do
  -- a probe that accepts nonsense must not answer
  if (← accepted (mkConst ``False) (mkConst ``True.intro) []) || (← accepted (mkConst ``False) (mkConst `no.such) []) ||
      (← accepted (mkConst ``False) (← mkSorry (mkConst ``False) true) []) || !(← accepted (mkConst ``True) (mkConst ``True.intro) []) then
    throwError "the kernel is not being asked"
  let some c := (← getEnv).find? n | throwError "no declaration {n}"
  unless ← isProp c.type do throwError "{n} is not a theorem"
  let lps := c.levelParams
  let rows ← forallTelescope c.type fun xs concl => do
    let mut rows : Array Json := #[]
    let body := (c.value? (allowOpaque := true)).map fun v => v.beta xs
    for x in xs, i in [0:xs.size] do
      let ty ← inferType x
      unless ← isProp ty do continue
      if (← x.fvarId!.getBinderInfo).isInstImplicit then continue
      let rest := xs.eraseIdxIfInBounds i
      let mut needed := concl.containsFVar x.fvarId!
      for y in rest do
        if (← inferType y).containsFVar x.fvarId! then needed := true
      let used := match body with | some b => b.containsFVar x.fvarId! | none => true
      let about := Json.mkObj [("premise", ← said ty), ("position", toJson i), ("this_proof_uses_it", toJson used)]
      if needed then
        rows := rows.push <| Json.mkObj [("variant", "without"), ("about", about), ("state", "not statable"), ("why", "the rest of the statement speaks of it")]
      else
        rows := rows.push (← variant "without" about (← mkForallFVars rest concl) lps beats)
        let back ← withLocalDeclD `h concl fun h => do mkForallFVars (rest.push h) ty
        rows := rows.push (← variant "converse" about back lps beats)
    if rows.isEmpty then return rows
    return rows.push (← variant "contradictory" (Json.mkObj [("premise", "all of them together"), ("position", toJson xs.size), ("this_proof_uses_it", Json.null)])
      (← mkForallFVars xs (mkConst ``False)) lps beats)
  let doc := Json.mkObj [("name", n.toString), ("statement", ← said c.type), ("variants", Json.arr rows)]
  IO.println ("PREMISES " ++ doc.compress)

end PremisesProbe
'''


def vary(names, file=None, seconds=20, using=()):
    """Compile what is needed and run the probe: the variants of each theorem, each tried both ways."""
    env, paths, foundation, _ = tree.lean_env()
    if file:
        rel = pathlib.Path(file).resolve().relative_to(tree.ROOT.resolve()).as_posix()
        mods, at = {tree.module_of(rel)}, {}
    else:
        g = D.load("edition") if D.EDITION.is_dir() else D.load()
        at = {n: g.names[g.find(n)] for n in names}
        rows = [g.rows[g.at[n]] for n in at.values()]
        mods = {r["module"] for r in rows}
        rel = None
    ours = sorted(m for m in mods if m.startswith(tree.SETTINGS["tree_root"]))
    if ours:
        p = subprocess.run([sys.executable, "-I", "-B", str(HERE / "tree.py"), "build", "-j", "3", "--quiet", "--only", *ours], capture_output=True, text=True, cwd=tree.REPO)
        rows = tree.read_json(tree.OUT / "STATUS.json")
        bad = [r for r, x in rows.items() if tree.module_of(r) in ours and not x.get("ok")]
        if p.returncode not in (0, 1) or bad:
            raise SystemExit(f"does not compile: {bad} " + (p.stdout + p.stderr)[-1500:])
    env["LEAN_PATH"] = os.pathsep.join([str(tree.OUT), *paths])
    foundation_roots = {p.name.split(".")[0] for p in pathlib.Path(paths[0]).iterdir()}
    roots = "[" + ", ".join(quoted(r) for r in sorted({tree.SETTINGS["tree_root"], *foundation_roots})) + "]"
    out = []
    with tempfile.TemporaryDirectory() as td:
        for n in names:
            src = pathlib.Path(td) / "Probe.lean"
            src.write_text("import Mathlib.Tactic\nimport Lean\n" + "".join(f"import {m}\n" for m in sorted(mods)) + LEAN.replace("ROOTS", roots).replace("USING", "#[" + ", ".join(map(quoted, using)) + "]") +
                           f"\nset_option Elab.async false\nset_option maxHeartbeats 0 in\nrun_cmd Command.liftTermElabM (PremisesProbe.probe {quoted(at.get(n, n))} {max(1, seconds) * 1000})\n", encoding="utf-8")
            p = subprocess.run(["lean", str(src)], env=env, capture_output=True, text=True, cwd=td, timeout=3000)
            got = [json.loads(x[9:]) for x in p.stdout.splitlines() if x.startswith("PREMISES ")]
            if len(got) != 1:
                raise SystemExit(f"{n}: the probe gave no answer: " + (p.stdout + p.stderr)[-2000:])
            got[0]["vacuous"] = {"proved": True, "refuted": False}.get(next((v["state"] for v in got[0]["variants"] if v["variant"] == "contradictory"), None))
            got[0]["variants"].sort(key=lambda v: (v["variant"] != "contradictory", v["variant"] != "without", RANK.get(v["state"], 3), v["about"]["position"]))
            out.append(got[0])
    return {"foundation": foundation["build_id"], "supplied": list(using), "automation": "omega, grind, simp_all, aesop, exact?; 64 small instances for a counterexample", "budget_each": f"{max(1, seconds) * 1000}k heartbeats", "theorems": out}


def quoted(name):
    return "`" + ".".join(p if tree.re.fullmatch(r"[^\W\d][\w'!?₀-₉]*", p) else f"«{p}»" for p in name.split("."))


def settle(name, as_, home):
    W, F = tree.read_json(home / "facts" / "wanted.json"), rows_of(home)
    if name not in W:
        ends = sorted(n for n in W if n.endswith("." + name))
        if len(ends) != 1:
            raise D.Refused(f"no one open statement {name}: {ends[:8] or 'none of that name'}")
        name = ends[0]
    w = W[name]
    yes = as_ == "proved"
    settled = {name: as_}
    others = []
    for pos, neg in (("equivalent", "equivalent_not"),):
        for t in w[pos] + w[neg]:
            others.append({"by": t, "same_sign": t in w[pos], "sig": (F.get(t) or {}).get("sig")})
    now, joint = [], []
    for t in w["assumes" if yes else "assumes_not"]:
        need = sorted(o for o, v in W.items() if o != name and v["state"] in ("open", "undecided") and t in v["assumes"] + v["assumes_not"])
        row = {"name": t, "sig": (F.get(t) or {}).get("sig"), "established": (F.get(t) or {}).get("established")}
        (joint if need else now).append({**row, **({"still_needs": need} if need else {})})
    dead = [{"name": t, "why": "its premise would be false: true, and about nothing"} for t in w["assumes_not" if yes else "assumes"]]
    down = collections.defaultdict(list)
    for n, r in F.items():
        for o in r.get("rests_on_open", ()):
            if o == name:
                down[tuple(sorted(x for x in r["rests_on_open"] if x != name))].append(n)
    held = [{"name": t, "relation": k} for k in ("conditional", "conditional_not") for t in w[k]]
    return {"wanted": name, "statement": w["statement"], "state_now": w["state"], "supposed": as_, "settles_itself": settled,
            "equivalences": others, "now_without_it": now, "joint": joint, "would_say_nothing": dead,
            "holds_under_further_hypotheses": held,
            "resting_on_it": {"alone": len(down.get((), [])), "with_others": {", ".join(k): len(v) for k, v in down.items() if k}},
            "means": "a supposition. Only a proof or a refutation of exactly this statement settles it"}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("sets"); p.add_argument("name"); p.add_argument("--limit", type=int, default=60)
    p = sub.add_parser("vary"); p.add_argument("names", nargs="+"); p.add_argument("--using", nargs="+", default=[]); p.add_argument("--file"); p.add_argument("--seconds", type=int, default=20)
    p = sub.add_parser("settle"); p.add_argument("name"); p.add_argument("--as", dest="as_", choices=("proved", "refuted"), required=True)
    a = ap.parse_args(argv)
    if a.cmd == "vary":
        res = vary(a.names, a.file, a.seconds, a.using)
    else:
        home = edition()
        doc = tree.read_json(home / "EDITION.json")
        res = {"of": {"revision": doc.get("revision"), "foundation": doc.get("foundation_build")},
               **(sets(a.name, home, a.limit) if a.cmd == "sets" else settle(a.name, a.as_, home))}
    print(json.dumps({"schema": SCHEMA, **res}, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
