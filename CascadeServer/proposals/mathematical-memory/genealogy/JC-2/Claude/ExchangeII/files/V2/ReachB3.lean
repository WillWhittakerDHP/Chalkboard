import Comparison
import New
import Lean
open Lean Meta
partial def go (env : Environment) (n : Name) (s : NameSet) : NameSet := Id.run do
  if s.contains n then return s
  let some m := env.getModuleIdxFor? n | return s
  unless [`Premises, `Adapters, `Comparison].contains env.header.moduleNames[m]! do return s
  let mut s := s.insert n
  let some c := env.find? n | return s
  for k in c.getUsedConstantsAsSet do s := go env k s
  return s
run_meta do
  let env ← getEnv
  for n in [`B3.R.lasting_partIssue, `B3.R.mentionSome_graph, `B3.R.resolves_iff_cells_partIssue, `B3.R.allResolve_iff_partIssue, `B3.R.allResolve_iff_resolves_of_exact, `B3.R.sufficient_partIssue_iff, `B3.R.mem_lasting_partIssue_iff, `B3.R.resolves_iff_inqImp, `B3.R.no_confused_iff_cells, `B3.R.allResolve_iff_resolves_pair, `B3.R.resolves_pair_iff_allResolve_cells, `B3.R.imposes_of_lasting, `B3.R.lasting_of_all, `B3.R.exists_forgetting_class_iff, `B3.R.graph_obsBase_iff, `B3.R.maximal_insufficient_eq_agree, `B3.R.onlyTogether_not_describable, `B3.R.isUpperSet_iff_exists_sufficient, `B3.R.isUpperSet_iff_exists_sufficient_tests, `B3.R.sufficient_iff_confusedPairs, `B3.R.sufficient_isNone_iff_cover, `B3.R.sufficient_records_iff, `B3.R.Model.exists_lasting_partIssue_iff_pairs, `B3.R.Model.exists_lasting_partIssue_length_le, `B3.R.needed_iff_cells, `B3.R.rneeded_graph_iff, `B3.R.graph_obsExcludes_iff, `B3.R.Greedy.exists_sufficient_append, `B3.R.Greedy.length_le_of_sufficient, `B3.R.pExcludes_iff_forall_obs, `B3.R.graph_obs_eq_pair, `B3.R.allBut_kWitnessed_iff, `B3.R.settleableOn_of_recurs, `B3.R.exists_report_zero_iff_cover, `B3.R.insert_criterion_needs_new, `B3.R.residue_le_iff, `B3.R.settleable_iff_no_obstruction, `B3.R.residue_eq_zero_iff, `B3.R.resolves_iff_hits, `B3.R.forall_not_settleableFrom_iff, `B3.R.allResolve_withSilence_iff, `B3.R.shared_polarity, `B3.R.restrictions_decided_iff, `B3.R.perResponse_eq_obstruction, `B3.R.hull_does_not_update, `B3.R.mentionSome_down, `B3.R.Covered.not_preserved, `B3.R.settleable_iff_exists_splitOnRoute, `B3.R.not_settleable_indicators, `B3.R.settleable_one_iff] do
    let s := go env n {}
    let l := s.toList.filter fun k => k != n && !k.isInternal && !(match env.find? k with | some (.thmInfo _) => false | _ => true)
    let some c := env.find? n | logInfo m!"missing {n}"
    let d := c.getUsedConstantsAsSet
    logInfo m!"@@{n}: DIRECT {l.filter d.contains} | DEEP {l.filter (!d.contains ·)}"
