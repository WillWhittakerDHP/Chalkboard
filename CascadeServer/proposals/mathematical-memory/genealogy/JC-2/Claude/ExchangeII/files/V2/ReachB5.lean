import B5Compare
import Lean
open Lean Meta
partial def go (env : Environment) (n : Name) (s : NameSet) : NameSet := Id.run do
  if s.contains n then return s
  let some m := env.getModuleIdxFor? n | return s
  unless [`B5Shared, `B5Rounds, `B5Acting, `B5Cube, `B5Compare].contains env.header.moduleNames[m]! do return s
  let mut s := s.insert n
  let some c := env.find? n | return s
  for k in c.getUsedConstantsAsSet do s := go env k s
  return s
run_meta do
  let env ← getEnv
  for n in [`B5.Compare.lasting_partIssue, `B5.Compare.mentionSome_graph, `B5.Compare.resolves_iff_cells_partIssue, `B5.Compare.allResolve_iff_partIssue, `B5.Compare.allResolve_iff_resolves_of_exact, `B5.Compare.sufficient_partIssue_iff, `B5.Compare.mem_lasting_partIssue_iff, `B5.Compare.resolves_iff_inqImp, `B5.Compare.no_confused_iff_cells, `B5.Compare.allResolve_iff_resolves_pair, `B5.Compare.resolves_pair_iff_allResolve_cells, `B5.Compare.imposes_of_lasting, `B5.Compare.lasting_of_all, `B5.Compare.exists_forgetting_class_iff, `B5.Compare.graph_obsBase_iff, `B5.Compare.maximal_insufficient_eq_agree, `B5.Compare.onlyTogether_not_describable, `B5.Compare.isUpperSet_iff_exists_sufficient, `B5.Compare.isUpperSet_iff_exists_sufficient_tests, `B5.Compare.sufficient_iff_confusedPairs, `B5.Compare.sufficient_isNone_iff_cover, `B5.Compare.sufficient_records_iff, `B5.Compare.exists_lasting_partIssue_iff_pairs, `B5.Compare.exists_lasting_partIssue_length_le, `B5.Compare.needed_iff_cells, `B5.Compare.rneeded_graph_iff, `B5.Compare.graph_obsExcludes_iff, `B5.Compare.exists_sufficient_append, `B5.Compare.length_le_of_sufficient, `B5.Compare.pExcludes_iff_forall_obs, `B5.Compare.graph_obs_eq_pair, `B5.Compare.allBut_kWitnessed_iff, `B5.Compare.settleableOn_of_recurs, `B5.Compare.exists_report_zero_iff_cover, `B5.Compare.insert_criterion_needs_new, `B5.Compare.residue_le_iff, `B5.Compare.settleable_iff_no_obstruction, `B5.Compare.residue_eq_zero_iff, `B5.Compare.resolves_iff_hits, `B5.Compare.forall_not_settleableFrom_iff, `B5.Compare.allResolve_withSilence_iff, `B5.Compare.shared_polarity, `B5.Compare.restrictions_decided_iff, `B5.Compare.perResponse_eq_obstruction, `B5.Compare.hull_does_not_update, `B5.Compare.mentionSome_down, `B5.Compare.not_preserved, `B5.Compare.settleable_iff_exists_splitOnRoute, `B5.Compare.not_settleable_indicators, `B5.Compare.settleable_one_iff] do
    let s := go env n {}
    let l := s.toList.filter fun k => k != n && !k.isInternal && !(match env.find? k with | some (.thmInfo _) => false | _ => true)
    let some c := env.find? n | logInfo m!"missing {n}"
    let d := c.getUsedConstantsAsSet
    logInfo m!"@@{n}: DIRECT {l.filter d.contains} | DEEP {l.filter (!d.contains ·)}"
