import VG1
import VG2
import VG3
open Lean Elab Command
def direct (env : Environment) (n : Name) (p : Name) : Array Name :=
  ((env.find? n).map fun i => (i.getUsedConstantsAsSet.toArray.filter fun m => p.isPrefixOf m && m != n)).getD #[]
partial def reachN (env : Environment) (p : Name) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | a :: t => if seen.contains a then reachN env p t seen else reachN env p ((direct env a p).toList ++ t) (seen.insert a)
def thms (env : Environment) (p : Name) (n : Name) : List Name :=
  ((reachN env p [n] {}).toList.filter fun m => m != n && !m.isInternal && match env.find? m with | some (.thmInfo _) => true | _ => false)
run_cmd do
  let env ← getEnv
  for n in [`G2.blind,`G2.one_list_later,`G2.one_list_perm,`G2.separate_sharp,`G2.merge_near,`G2.merge_sharp,`G2.one_list_shorter,`G2.one_list_behaviours,`G2.forgetting,`G2.forgetting_class_corpus,`G2.forgetting_word_corpus,`G2.forgetting_blind] do
    logInfo m!"{n} <- {thms env `G2 n}"
  for n in [`G1.supports_iff,`G1.linked_iff,`G1.one_bit,`G1.verdict_safe,`G1.any_record_iff,`G1.blame_instance,`G1.quarrels_iff,`G1.links_iff] do
    logInfo m!"{n} <- {thms env `G1 n}; Fair: {direct env n `Fair}"
  for n in [`G3.price,`G3.truth_keeps,`G3.any_verdict_can_be_settled,`G3.every_order_iff,`G3.two_camps] do
    logInfo m!"{n} <- {thms env `G3 n}"
