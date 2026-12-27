import Lean
import Compare2
import Further
import B5Compare
import B5New
open Lean
partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: r, s => if s.contains n then reach env r s else match env.find? n with
    | none => reach env r (s.insert n)
    | some c => reach env (c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList)) ++ r) (s.insert n)
def modOf (env : Environment) (n : Name) : Name := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
def norm (c : ConstantInfo) : Expr := c.type.instantiateLevelParams c.levelParams ((List.range c.levelParams.length).map fun i => .param (.num `u i))
run_cmd do
  let env ← getEnv
  let b1 := [`Acts,`Lists,`Tools,`Compare1,`Compare2]
  let b5 := [`B5Shared,`B5Rounds,`B5Acting,`B5Cube,`B5Compare]
  let lines (s : NameSet) (ms : List Name) : Elab.Command.CommandElabM (Nat × List Name) := do
    let mut t := 0; let mut l := []
    for n in s.toList do
      if ms.contains (modOf env n) then
        if let some r ← findDeclarationRanges? n then
          if !n.isInternalDetail && !(n.getPrefix != .anonymous && (env.find? n matches some (.ctorInfo _) | some (.recInfo _))) then
            t := t + (r.range.endPos.line - r.range.pos.line + 1); l := n :: l
    return (t, l)
  let thms := env.constants.fold (init := #[]) fun a n c => if [`Compare1,`Compare2].contains (modOf env n) && !n.isInternalDetail && (c matches .thmInfo _) then a.push n else a
  let mine5 := env.constants.fold (init := #[]) fun a n c => if modOf env n == `B5Compare && !n.isInternalDetail && (c matches .thmInfo _) then a.push (n, norm c) else a
  for n in thms do
    let some c := env.find? n | continue
    let ty := norm c
    for (m, t) in mine5 do
      if t == ty then
        let r1 := reach env [n] {}; let r5 := reach env [m] {}
        let own (k : Name) : Elab.Command.CommandElabM Nat := do
          let some r ← findDeclarationRanges? k | return 0
          return r.range.endPos.line - r.range.pos.line + 1
        let (t1, l1) ← lines r1 b1; let (t5, _) ← lines r5 b5
        IO.println s!"{n.getString!}\t{m.getString!}\t{← own n}\t{← own m}\t{t1}\t{t5}\t{" ".intercalate ((l1.filter (· != n)).map (·.toString))}"
