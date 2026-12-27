import B5Compare
import B5New
#print axioms B5.Compare.lasting_partIssue
#print axioms B5.Compare.mentionSome_graph
#print axioms B5.Compare.mentionSome_down
#print axioms B5.Compare.resolves_iff_cells_partIssue
#print axioms B5.Compare.allResolve_iff_partIssue
#print axioms B5.Compare.allResolve_iff_resolves_of_exact
#print axioms B5.Compare.allResolve_withSilence_iff
#print axioms B5.Compare.resolves_iff_inqImp
#print axioms B5.Compare.no_confused_iff_cells
#print axioms B5.Compare.allResolve_iff_resolves_pair
#print axioms B5.Compare.resolves_pair_iff_allResolve_cells
#print axioms B5.Compare.needed_iff_cells
#print axioms B5.Compare.rneeded_graph_iff
#print axioms B5.Compare.insert_criterion_needs_new
#print axioms B5.Compare.hull_does_not_update
#print axioms B5.Compare.restrictions_decided_iff
#print axioms B5.Compare.allBut_kWitnessed_iff
#print axioms B5.Compare.graph_obsBase_iff
#print axioms B5.Compare.resolves_iff_hits
#print axioms B5.Compare.perResponse_eq_obstruction
#print axioms B5.Compare.graph_obsExcludes_iff
#print axioms B5.Compare.graph_obs_eq_pair
#print axioms B5.Compare.pExcludes_iff_forall_obs
#print axioms B5.Compare.sufficient_partIssue_iff
#print axioms B5.Compare.maximal_insufficient_eq_agree
#print axioms B5.Compare.onlyTogether_not_describable
#print axioms B5.Compare.isUpperSet_iff_exists_sufficient_tests
#print axioms B5.Compare.isUpperSet_iff_exists_sufficient
#print axioms B5.Compare.sufficient_iff_confusedPairs
#print axioms B5.Compare.sufficient_isNone_iff_cover
#print axioms B5.Compare.exists_sufficient_append
#print axioms B5.Compare.length_le_of_sufficient
#print axioms B5.Compare.settleableOn_of_recurs
#print axioms B5.Compare.exists_report_zero_iff_cover
#print axioms B5.Compare.residue_le_iff
#print axioms B5.Compare.residue_eq_zero_iff
#print axioms B5.Compare.settleable_iff_no_obstruction
#print axioms B5.Compare.forall_not_settleableFrom_iff
#print axioms B5.Compare.shared_polarity
#print axioms B5.Compare.settleable_iff_exists_splitOnRoute
#print axioms B5.Compare.not_settleable_indicators
#print axioms B5.Compare.settleable_one_iff
#print axioms B5.Compare.sufficient_records_iff
#print axioms B5.Compare.mem_lasting_partIssue_iff
#print axioms B5.Compare.exists_lasting_partIssue_length_le
#print axioms B5.Compare.exists_lasting_partIssue_iff_pairs
#print axioms B5.Compare.exists_forgetting_class_iff
#print axioms B5.Compare.not_preserved
#print axioms B5.Compare.imposes_of_lasting
#print axioms B5.Compare.lasting_of_all
#print axioms B5.exists_list_cubic
#print axioms B5.dated_of_settled
#print axioms B5.marginals_fix_iff
#print axioms B5.Compare.exists_forgetting_cubic
run_cmd do
  let env ← Lean.getEnv
  for (a,b) in [
(`Cascade.Inquiry.DisturbingTests.AdaptivePlans.lasting_partIssue,`B5.Compare.lasting_partIssue),
(`Cascade.Inquiry.Issues.MentionSome.mentionSome_graph,`B5.Compare.mentionSome_graph),
(`Cascade.Inquiry.Issues.MentionSome.mentionSome_down,`B5.Compare.mentionSome_down),
(`Cascade.Inquiry.Issues.MentionSome.resolves_iff_cells_partIssue,`B5.Compare.resolves_iff_cells_partIssue),
(`Cascade.Inquiry.Schema.Bridge.Rel.allResolve_iff_partIssue,`B5.Compare.allResolve_iff_partIssue),
(`Cascade.Inquiry.Schema.Bridge.Rel.allResolve_iff_resolves_of_exact,`B5.Compare.allResolve_iff_resolves_of_exact),
(`Cascade.Inquiry.Schema.Bridge.Rel.allResolve_withSilence_iff,`B5.Compare.allResolve_withSilence_iff),
(`Cascade.Inquiry.Issues.PartitionDecomposition.resolves_iff_inqImp,`B5.Compare.resolves_iff_inqImp),
(`Cascade.Inquiry.Issues.ResidualPairs.no_confused_iff_cells,`B5.Compare.no_confused_iff_cells),
(`Cascade.Inquiry.Schema.Bridge.Residual.allResolve_iff_resolves_pair,`B5.Compare.allResolve_iff_resolves_pair),
(`Cascade.Inquiry.Schema.Bridge.Residual.resolves_pair_iff_allResolve_cells,`B5.Compare.resolves_pair_iff_allResolve_cells),
(`Cascade.Inquiry.Schema.Bridge.Residual.needed_iff_cells,`B5.Compare.needed_iff_cells),
(`Cascade.Inquiry.Schema.Bridge.Residual.rneeded_graph_iff,`B5.Compare.rneeded_graph_iff),
(`Cascade.Inquiry.RestrictionFutures.Limits.AddedSituation.insert_criterion_needs_new,`B5.Compare.insert_criterion_needs_new),
(`Cascade.Family.Hull.Limits.Restriction.hull_does_not_update,`B5.Compare.hull_does_not_update),
(`Cascade.Family.Hull.ResponseSets.restrictions_decided_iff,`B5.Compare.restrictions_decided_iff),
(`Cascade.Inquiry.Issues.ObstructionBreaking.allBut_kWitnessed_iff,`B5.Compare.allBut_kWitnessed_iff),
(`Cascade.Support.Resolution.ObstructionCatalogue.graph_obsBase_iff,`B5.Compare.graph_obsBase_iff),
(`Cascade.Support.Resolution.ObstructionCatalogue.resolves_iff_hits,`B5.Compare.resolves_iff_hits),
(`Cascade.Support.Resolution.ObstructionCatalogue.perResponse_eq_obstruction,`B5.Compare.perResponse_eq_obstruction),
(`Cascade.Support.Resolution.ObstructionCatalogue.graph_obsExcludes_iff,`B5.Compare.graph_obsExcludes_iff),
(`Cascade.Support.Resolution.ObstructionCatalogue.graph_obs_eq_pair,`B5.Compare.graph_obs_eq_pair),
(`Cascade.Support.Resolution.Examples.PairObstructions.pExcludes_iff_forall_obs,`B5.Compare.pExcludes_iff_forall_obs),
(`Cascade.Choice.Transversal.sufficient_partIssue_iff,`B5.Compare.sufficient_partIssue_iff),
(`Cascade.Choice.Describability.maximal_insufficient_eq_agree,`B5.Compare.maximal_insufficient_eq_agree),
(`Cascade.Choice.Describability.onlyTogether_not_describable,`B5.Compare.onlyTogether_not_describable),
(`Cascade.Choice.Transversal.isUpperSet_iff_exists_sufficient_tests,`B5.Compare.isUpperSet_iff_exists_sufficient_tests),
(`Cascade.Choice.Transversal.isUpperSet_iff_exists_sufficient,`B5.Compare.isUpperSet_iff_exists_sufficient),
(`Cascade.Choice.Transversal.sufficient_iff_confusedPairs,`B5.Compare.sufficient_iff_confusedPairs),
(`Cascade.Choice.Transversal.sufficient_isNone_iff_cover,`B5.Compare.sufficient_isNone_iff_cover),
(`Cascade.Choice.Transversal.Greedy.exists_sufficient_append,`B5.Compare.exists_sufficient_append),
(`Cascade.Choice.Transversal.Greedy.length_le_of_sufficient,`B5.Compare.length_le_of_sufficient),
(`Cascade.Settling.Remedies.settleableOn_of_recurs,`B5.Compare.settleableOn_of_recurs),
(`Cascade.Choice.Transversal.exists_report_zero_iff_cover,`B5.Compare.exists_report_zero_iff_cover),
(`Cascade.Settling.residue_le_iff,`B5.Compare.residue_le_iff),
(`Cascade.Settling.residue_eq_zero_iff,`B5.Compare.residue_eq_zero_iff),
(`Cascade.Settling.settleable_iff_no_obstruction,`B5.Compare.settleable_iff_no_obstruction),
(`Cascade.Settling.Obstructions.forall_not_settleableFrom_iff,`B5.Compare.forall_not_settleableFrom_iff),
(`Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests.shared_polarity,`B5.Compare.shared_polarity),
(`Cascade.Choice.Transversal.Allowance.settleable_iff_exists_splitOnRoute,`B5.Compare.settleable_iff_exists_splitOnRoute),
(`Cascade.Choice.Describability.not_settleable_indicators,`B5.Compare.not_settleable_indicators),
(`Cascade.Choice.Describability.Examples.DuplicatedCase.settleable_one_iff,`B5.Compare.settleable_one_iff),
(`Cascade.Choice.Transversal.sufficient_records_iff,`B5.Compare.sufficient_records_iff),
(`Cascade.Inquiry.DisturbingTests.AdaptivePlans.mem_lasting_partIssue_iff,`B5.Compare.mem_lasting_partIssue_iff),
(`Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model.exists_lasting_partIssue_length_le,`B5.Compare.exists_lasting_partIssue_length_le),
(`Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model.exists_lasting_partIssue_iff_pairs,`B5.Compare.exists_lasting_partIssue_iff_pairs),
(`Cascade.State.Observation.ResetWords.exists_forgetting_class_iff,`B5.Compare.exists_forgetting_class_iff),
(`Cascade.Inquiry.DisturbingTests.AdaptivePlans.Covered.not_preserved,`B5.Compare.not_preserved),
(`Cascade.Organization.Occupancy.LosingLinks.imposes_of_lasting,`B5.Compare.imposes_of_lasting),
(`Cascade.Organization.Occupancy.LosingLinks.lasting_of_all,`B5.Compare.lasting_of_all)
] do
    let some x := env.find? a | throwError "no {a}"
    let some y := env.find? b | throwError "no {b}"
    unless x.type == y.type && x.levelParams == y.levelParams do Lean.logInfo m!"DIFF {a}"
  Lean.logInfo "types compared"
