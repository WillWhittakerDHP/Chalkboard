import Lean
/-! Census tool: prints groups of corpus constants equal up to alpha, binder order, levels.
argument modules come from modules.txt; Mathlib comparison by key. -/
open Lean Meta

partial def eraseLv (e : Expr) : Expr :=
  e.replace fun
    | .sort l => some (.sort (if l.isZero then .zero else .succ .zero))
    | .const n _ => some (.const n [])
    | .mdata _ b => some (eraseLv b)
    | _ => none

/-- key: conclusion with bound telescope variables numbered in order of first occurrence, and the sorted hashes of
the hypotheses' types after the same numbering. -/
def telescope (isLam : Bool) (e : Expr) : Array Expr × Expr := Id.run do
  let mut e := e
  let mut tys := #[]
  let mut i := 0
  repeat
    match e with
    | .forallE _ t b _ =>
      if isLam then break
      tys := tys.push t; let fv := mkFVar ⟨.num `x i⟩; tys := tys.set! i (t); e := b.instantiate1 fv; i := i+1
    | .lam _ t b _ =>
      if !isLam then break
      tys := tys.push t; let fv := mkFVar ⟨.num `x i⟩; e := b.instantiate1 fv; i := i+1
    | .mdata _ b => e := b
    | _ => break
  return (tys, e)

partial def order (e : Expr) (seen : Array Expr) : StateM (Std.HashSet UInt64) (Array Expr) := do
  if !e.hasFVar then return seen
  if e.isFVar then return (if seen.contains e then seen else seen.push e)
  if (← get).contains e.hash then return seen
  modify (·.insert e.hash)
  match e with
  | .app f a => order a (← order f seen)
  | .lam _ t b _ | .forallE _ t b _ => order b (← order t seen)
  | .letE _ t v b _ => order b (← order v (← order t seen))
  | .proj _ _ b | .mdata _ b => order b seen
  | _ => return seen

def key (isLam : Bool) (e : Expr) : UInt64 × UInt64 := Id.run do
  let (tys, c) := telescope isLam (eraseLv e)
  let mut seen := ((order c #[]).run {}).1
  -- pull in the variables of types, conclusion-first
  let mut k := 0
  while k < seen.size do
    if let .fvar ⟨.num _ i⟩ := seen[k]! then
      seen := ((order tys[i]! seen).run {}).1
    k := k + 1
  -- hypotheses not occurring
  for i in [0:tys.size] do
    let fv := mkFVar ⟨.num `x i⟩
    unless seen.contains fv do
      seen := ((order tys[i]! seen).run {}).1
  let sub (e : Expr) : Expr := e.replace fun x =>
    if x.isFVar then (match seen.idxOf? x with | some j => some (mkFVar ⟨.num `y j⟩) | none => some (mkConst `free)) else none
  let hs := (tys.map fun t => (sub t).hash).qsort (· < ·)
  return ((sub c).hash, hash hs)

end
