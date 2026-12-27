import CompareB
import Lean
open Lean Meta
partial def go (env : Environment) (n : Name) (s : NameSet) : NameSet := Id.run do
  if s.contains n then return s
  let some m := env.getModuleIdxFor? n | return s
  unless [`Shared, `Settling, `Disturbing, `Compare, `CompareB].contains env.header.moduleNames[m]! do return s
  let mut s := s.insert n
  let some c := env.find? n | return s
  for k in c.getUsedConstantsAsSet do s := go env k s
  return s
run_meta do
  let env ← getEnv
  for n in [`B4.Compare.lasting_partIssue, `B4.Compare.mentionSome_graph, `B4.Compare.resolves_iff_cells_partIssue, `B4.Compare.allResolve_iff_partIssue, `B4.Compare.allResolve_iff_resolves_of_exact, `B4.Compare.sufficient_partIssue_iff, `B4.Compare.mem_lasting_partIssue_iff, `B4.Compare.resolves_iff_inqImp, `B4.Compare.no_confused_iff_cells, `B4.Compare.allResolve_iff_resolves_pair, `B4.Compare.resolves_pair_iff_allResolve_cells, `B4.Compare.imposes_of_lasting, `B4.Compare.lasting_of_all, `B4.Compare.exists_forgetting_class_iff, `B4.Compare.graph_obsBase_iff, `B4.Compare.maximal_insufficient_eq_agree, `B4.Compare.onlyTogether_not_describable, `B4.Compare.isUpperSet_iff_exists_sufficient, `B4.Compare.isUpperSet_iff_exists_sufficient_tests, `B4.Compare.sufficient_iff_confusedPairs, `B4.Compare.sufficient_isNone_iff_cover, `B4.Compare.sufficient_records_iff, `B4.Compare.exists_lasting_partIssue_iff_pairs, `B4.Compare.exists_lasting_partIssue_length_le, `B4.Compare.needed_iff_cells, `B4.Compare.rneeded_graph_iff, `B4.Compare.graph_obsExcludes_iff, `B4.Compare.greedy_exists_sufficient_append, `B4.Compare.greedy_length_le_of_sufficient, `B4.Compare.pExcludes_iff_forall_obs, `B4.Compare.graph_obs_eq_pair, `B4.Compare.allBut_kWitnessed_iff, `B4.Compare.settleableOn_of_recurs, `B4.Compare.exists_report_zero_iff_cover, `B4.Compare.insert_criterion_needs_new, `B4.Compare.residue_le_iff, `B4.Compare.settleable_iff_no_obstruction, `B4.Compare.residue_eq_zero_iff, `B4.Compare.resolves_iff_hits, `B4.Compare.forall_not_settleableFrom_iff, `B4.Compare.allResolve_withSilence_iff, `B4.Compare.shared_polarity, `B4.Compare.restrictions_decided_iff, `B4.Compare.perResponse_eq_obstruction, `B4.Compare.hull_does_not_update, `B4.Compare.mentionSome_down, `B4.Compare.not_preserved, `B4.Compare.settleable_iff_exists_splitOnRoute, `B4.Compare.not_settleable_indicators, `B4.Compare.settleable_one_iff] do
    let s := go env n {}
    let l := s.toList.filter fun k => k != n && !k.isInternal && !(match env.find? k with | some (.thmInfo _) => false | _ => true)
    let some c := env.find? n | logInfo m!"missing {n}"
    let d := c.getUsedConstantsAsSet
    logInfo m!"@@{n}: DIRECT {l.filter d.contains} | DEEP {l.filter (!d.contains ·)}"
