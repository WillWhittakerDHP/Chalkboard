"""Every declaration of a built Cascade project, read the same way under any Lean: statement and body by structure, kind, axioms, attributes, computability."""
import collections, hashlib, json, os, pathlib, subprocess, sys
P = pathlib.Path(sys.argv[1]); W = pathlib.Path(sys.argv[2]); W.mkdir(parents=True, exist_ok=True)
LEAN = r'''
open Lean Meta
partial def h (e : Expr) : StateM (Std.HashMap USize UInt64) UInt64 := do
  let k := unsafe ptrAddrUnsafe e
  if let some r := (← get).get? k then return r
  let lv (l : Level) : UInt64 := hash (toString l)
  let r ← match e with
    | .bvar i => pure (mixHash 11 (hash i))
    | .fvar _ | .mvar _ => pure 12
    | .sort l => pure (mixHash 13 (lv l))
    | .const n ls => pure (ls.foldl (fun a l => mixHash a (lv l)) (mixHash 14 (hash n.toString)))
    | .app f a => return ← (do let r := mixHash 15 (mixHash (← h f) (← h a)); modify (·.insert k r); pure r)
    | .lam _ t b i => pure (mixHash (16 + hash (toString (repr i))) (mixHash (← h t) (← h b)))
    | .forallE _ t b i => pure (mixHash (17 + hash (toString (repr i))) (mixHash (← h t) (← h b)))
    | .letE _ t v b _ => pure (mixHash 18 (mixHash (← h t) (mixHash (← h v) (← h b))))
    | .lit (.natVal n) => pure (mixHash 19 (hash (toString n)))
    | .lit (.strVal s) => pure (mixHash 20 (hash s))
    | .mdata _ b => h b
    | .proj n i b => pure (mixHash 21 (mixHash (hash n.toString) (mixHash (hash i) (← h b))))
  modify (·.insert k r); pure r
def one (e : Expr) : String := toString ((h e).run' {} |>.run)
run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  let out ← IO.FS.Handle.mk "OUT" .write
  let own (m : Name) := OWN.contains m.getRoot.toString
  let simp ← getSimpTheorems
  for (n, c) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if !own m then continue
    let kind := match c with
      | .thmInfo _ => "theorem" | .defnInfo d => if d.safety == .safe then "def" else "def-unsafe" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    let body := match c with
      | .defnInfo d => one d.value | .opaqueInfo d => one d.value
      | .inductInfo d => toString d.ctors ++ toString d.numParams ++ toString d.numIndices | .recInfo d => String.intercalate "," (d.rules.map fun r => one r.rhs) | _ => ""
    let axs := (← collectAxioms n).toList.map toString |>.mergeSort
    let red := match ← getReducibilityStatus n with | .reducible => "r" | .irreducible => "i" | .semireducible => "s" | _ => "o"
    let attrs := String.join [red, if ← isInstance n then "I" else "", if Lean.isClass env n then "C" else "", if simp.isLemma (.decl n) || simp.isDeclToUnfold n then "S" else "",
      if (getExternAttrData? env n).isSome then "E" else "", if (Compiler.getImplementedBy? env n).isSome then "B" else "", if isStructure env n then "T" else ""]
    let comp := if isNoncomputable env n then "non" else if (IR.findEnvDecl env n).isSome then "ir" else "-"
    out.putStrLn (String.intercalate "\t" [m.toString, n.toString, kind, toString c.levelParams.length, one c.type, body, String.intercalate "," axs, attrs, comp])
'''
lib = P / ".lake/build/lib/lean"
mods = sorted(".".join(o.relative_to(lib).with_suffix("").parts) for o in lib.rglob("*.olean") if (P / o.relative_to(lib).with_suffix(".lean")).exists())
mods = [m for m in mods if m not in ("Docs", "CorpusAudit") and not m.startswith("CascadeMemory")]
roots = sorted({m.split(".")[0] for m in mods})
src = "import Lean\n" + "".join(f"import {m}\n" for m in mods) + LEAN.replace("OUT", str(W / "rows.tsv")).replace("OWN", "[" + ", ".join(f'"{r}"' for r in roots) + "]")
(W / "Read.lean").write_text(src)
p = subprocess.run(["lake", "env", "lean", str(W / "Read.lean")], cwd=P, capture_output=True, text=True)
if p.returncode:
    print("reader failed", (p.stdout + p.stderr)[:3000]); sys.exit(1)
F = ("kind", "levels", "type", "body", "axioms", "attrs", "comp")
rows = {}
for line in open(W / "rows.tsv", encoding="utf-8"):
    m, n, *v = line.rstrip("\n").split("\t")
    rows[m, n] = dict(zip(F, v))
json.dump([[m, n, *v.values()] for (m, n), v in sorted(rows.items())], open(W / "rows.json", "w"), ensure_ascii=False)
d = lambda x: hashlib.sha256("\n".join(x).encode()).hexdigest()[:8]
print(json.dumps({"modules": len(mods), "rows": len(rows), "names": d(f"{m} {n}" for m, n in sorted(rows)), **{f: d(f"{m} {n} {v[f]}" for (m, n), v in sorted(rows.items())) for f in F},
                  "kinds": collections.Counter(v["kind"] for v in rows.values()), "comp": collections.Counter(v["comp"] for v in rows.values())}))
