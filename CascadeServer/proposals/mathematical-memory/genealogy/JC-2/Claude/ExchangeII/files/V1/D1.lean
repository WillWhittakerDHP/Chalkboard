import Lean
import Compare1
import Compare2
open Lean
def mods : List Name := [`Acts, `Lists, `Tools]
def thy (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | none => false
  | some i => mods.contains env.header.moduleNames[i.toNat]!
partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: r, s => if s.contains n then reach env r s else match env.find? n with
    | none => reach env r s
    | some c => if n.isInternal || thy env n || (`B1).isPrefixOf n then
        reach env (((c.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList)) ++ r) (s.insert n) else reach env r s
run_cmd do
  let env ← getEnv
  let isT := fun n => (env.find? n).elim false fun | .thmInfo _ => true | _ => false
  for (n, c) in env.constants.map₁.toList do
    if (`B1).isPrefixOf n && !n.isInternal && isT n then
      let s := reach env [n] {}
      let l := s.toList.filter fun m => thy env m && isT m && !m.isInternal
      IO.println s!"{n} :: {l}"
