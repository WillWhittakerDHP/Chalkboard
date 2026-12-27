import Lean
import Main
open Lean
partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: r, s => if s.contains n then reach env r s else match env.find? n with
    | none => reach env r (s.insert n)
    | some c => reach env (c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList)) ++ r) (s.insert n)
run_cmd do
  let env ← getEnv
  let l := env.constants.fold (init := []) fun a n c => if (`A1.Rival).isPrefixOf n && !n.isInternalDetail then n :: a else a
  for n in l do
    let r := reach env [n] {}
    let cas := r.toList.filter fun k => ((env.getModuleIdxFor? k).elim false fun i => let m := env.header.moduleNames[i.toNat]!; (`CascadeMemory).isPrefixOf m || (`Cascade).isPrefixOf m || (`Inquiry).isPrefixOf m) && ((env.find? k).elim false (· matches .thmInfo _)) && !k.isInternal
    IO.println s!"{n} act {r.contains `Acts.Act} sorry {r.contains ``sorryAx} corpus theorems {cas}"
