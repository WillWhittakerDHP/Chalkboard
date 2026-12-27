import B2CmpA
import B2CmpB
import B2CmpC
import B2New
import Cascade.Observation
import CascadeMemory.Choice.Describability.AgreeSets
import CascadeMemory.Choice.Describability.AllowanceThreshold
import CascadeMemory.Choice.Describability.Obstructions
import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Choice.Transversal.Covers
import CascadeMemory.Choice.Transversal.QuestionTrees
import CascadeMemory.Choice.Transversal.RecordSubfamilies
import CascadeMemory.Choice.Transversal.SufficiencyQueries
import CascadeMemory.Family.Hull.Limits.Restriction
import CascadeMemory.Family.Hull.ResponseSets
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.Inquiry.Issues.MentionSome
import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Inquiry.Issues.PartitionDecomposition
import CascadeMemory.Inquiry.Issues.ResidualPairs
import CascadeMemory.Inquiry.RestrictionFutures.Limits.AddedSituation
import CascadeMemory.Inquiry.Schema.RelationalContext
import CascadeMemory.Inquiry.Schema.Residual
import CascadeMemory.Inquiry.Schema.Resolves
import CascadeMemory.Inquiry.Schema.Silence
import CascadeMemory.Organization.Occupancy.LosingLinks
import CascadeMemory.Settling.Obstructions.ChangingAccess
import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Settling.Remedies.RecurringTests
import CascadeMemory.Settling.Remedies.SuppliedHypotheses
import CascadeMemory.Settling.Strategies.Residue
import CascadeMemory.State.Observation.ForgettingWords
import CascadeMemory.Support.Resolution.ObstructionCatalogue
import Inquiry.Resolution
/-! Each comparison theorem has literally the type of the original (only here are the originals named). -/
example : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.lasting_partIssue := @RivalCompare.lasting_partIssue
example : type_of% @Cascade.Inquiry.Issues.MentionSome.mentionSome_graph := @RivalCompare.mentionSome_graph
example : type_of% @Cascade.Inquiry.Issues.MentionSome.resolves_iff_cells_partIssue := @RivalCompare.resolves_iff_cells_partIssue
example : type_of% @Cascade.Inquiry.Schema.Bridge.Rel.allResolve_iff_partIssue := @RivalCompare.allResolve_iff_partIssue
example : type_of% @Cascade.Inquiry.Schema.Bridge.Rel.allResolve_iff_resolves_of_exact := @RivalCompare.allResolve_iff_resolves_of_exact
example : type_of% @Cascade.Choice.Transversal.sufficient_partIssue_iff := @RivalCompare.sufficient_partIssue_iff
example : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.mem_lasting_partIssue_iff := @RivalCompare.mem_lasting_partIssue_iff
example : type_of% @Cascade.Inquiry.Issues.PartitionDecomposition.resolves_iff_inqImp := @RivalCompare.resolves_iff_inqImp
example : type_of% @Cascade.Inquiry.Issues.ResidualPairs.no_confused_iff_cells := @RivalCompare.no_confused_iff_cells
example : type_of% @Cascade.Inquiry.Schema.Bridge.Residual.allResolve_iff_resolves_pair := @RivalCompare.allResolve_iff_resolves_pair
example : type_of% @Cascade.Inquiry.Schema.Bridge.Residual.resolves_pair_iff_allResolve_cells := @RivalCompare.resolves_pair_iff_allResolve_cells
example : type_of% @Cascade.Organization.Occupancy.LosingLinks.imposes_of_lasting := @RivalCompare.imposes_of_lasting
example : type_of% @Cascade.Organization.Occupancy.LosingLinks.lasting_of_all := @RivalCompare.lasting_of_all
example : type_of% @Cascade.State.Observation.ResetWords.exists_forgetting_class_iff := @RivalCompare.exists_forgetting_class_iff
example : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.graph_obsBase_iff := @RivalCompare.graph_obsBase_iff
example : type_of% @Cascade.Choice.Describability.maximal_insufficient_eq_agree := @RivalCompare.maximal_insufficient_eq_agree
example : type_of% @Cascade.Choice.Describability.onlyTogether_not_describable := @RivalCompare.onlyTogether_not_describable
example : type_of% @Cascade.Choice.Transversal.isUpperSet_iff_exists_sufficient := @RivalCompare.isUpperSet_iff_exists_sufficient
example : type_of% @Cascade.Choice.Transversal.isUpperSet_iff_exists_sufficient_tests := @RivalCompare.isUpperSet_iff_exists_sufficient_tests
example : type_of% @Cascade.Choice.Transversal.sufficient_iff_confusedPairs := @RivalCompare.sufficient_iff_confusedPairs
example : type_of% @Cascade.Choice.Transversal.sufficient_isNone_iff_cover := @RivalCompare.sufficient_isNone_iff_cover
example : type_of% @Cascade.Choice.Transversal.sufficient_records_iff := @RivalCompare.sufficient_records_iff
example : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model.exists_lasting_partIssue_iff_pairs := @RivalCompare.exists_lasting_partIssue_iff_pairs
example : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model.exists_lasting_partIssue_length_le := @RivalCompare.exists_lasting_partIssue_length_le
example : type_of% @Cascade.Inquiry.Schema.Bridge.Residual.needed_iff_cells := @RivalCompare.needed_iff_cells
example : type_of% @Cascade.Inquiry.Schema.Bridge.Residual.rneeded_graph_iff := @RivalCompare.rneeded_graph_iff
example : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.graph_obsExcludes_iff := @RivalCompare.graph_obsExcludes_iff
example : type_of% @Cascade.Choice.Transversal.Greedy.exists_sufficient_append := @RivalCompare.greedy_exists_sufficient_append
example : type_of% @Cascade.Choice.Transversal.Greedy.length_le_of_sufficient := @RivalCompare.greedy_length_le_of_sufficient
example : type_of% @Cascade.Support.Resolution.Examples.PairObstructions.pExcludes_iff_forall_obs := @RivalCompare.pExcludes_iff_forall_obs
example : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.graph_obs_eq_pair := @RivalCompare.graph_obs_eq_pair
example : type_of% @Cascade.Inquiry.Issues.ObstructionBreaking.allBut_kWitnessed_iff := @RivalCompare.allBut_kWitnessed_iff
example : type_of% @Cascade.Settling.Remedies.settleableOn_of_recurs := @RivalCompare.settleableOn_of_recurs
example : type_of% @Cascade.Choice.Transversal.exists_report_zero_iff_cover := @RivalCompare.exists_report_zero_iff_cover
example : type_of% @Cascade.Inquiry.RestrictionFutures.Limits.AddedSituation.insert_criterion_needs_new := @RivalCompare.insert_criterion_needs_new
example : type_of% @Cascade.Settling.residue_le_iff := @RivalCompare.residue_le_iff
example : type_of% @Cascade.Settling.settleable_iff_no_obstruction := @RivalCompare.settleable_iff_no_obstruction
example : type_of% @Cascade.Settling.residue_eq_zero_iff := @RivalCompare.residue_eq_zero_iff
example : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.resolves_iff_hits := @RivalCompare.resolves_iff_hits
example : type_of% @Cascade.Settling.Obstructions.forall_not_settleableFrom_iff := @RivalCompare.forall_not_settleableFrom_iff
example : type_of% @Cascade.Inquiry.Schema.Bridge.Rel.allResolve_withSilence_iff := @RivalCompare.allResolve_withSilence_iff
example : type_of% @Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests.shared_polarity := @RivalCompare.shared_polarity
example : type_of% @Cascade.Family.Hull.ResponseSets.restrictions_decided_iff := @RivalCompare.restrictions_decided_iff
example : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.perResponse_eq_obstruction := @RivalCompare.perResponse_eq_obstruction
example : type_of% @Cascade.Family.Hull.Limits.Restriction.hull_does_not_update := @RivalCompare.hull_does_not_update
example : type_of% @Cascade.Inquiry.Issues.MentionSome.mentionSome_down := @RivalCompare.mentionSome_down
example : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.Covered.not_preserved := @RivalCompare.covered_not_preserved
example : type_of% @Cascade.Choice.Transversal.Allowance.settleable_iff_exists_splitOnRoute := @RivalCompare.settleable_iff_exists_splitOnRoute
example : type_of% @Cascade.Choice.Describability.not_settleable_indicators := @RivalCompare.not_settleable_indicators
example : type_of% @Cascade.Choice.Describability.Examples.DuplicatedCase.settleable_one_iff := @RivalCompare.duplicated_settleable_one_iff

#print axioms RivalCompare.lasting_partIssue
#print axioms RivalCompare.mentionSome_graph
#print axioms RivalCompare.resolves_iff_cells_partIssue
#print axioms RivalCompare.allResolve_iff_partIssue
#print axioms RivalCompare.allResolve_iff_resolves_of_exact
#print axioms RivalCompare.sufficient_partIssue_iff
#print axioms RivalCompare.mem_lasting_partIssue_iff
#print axioms RivalCompare.resolves_iff_inqImp
#print axioms RivalCompare.no_confused_iff_cells
#print axioms RivalCompare.allResolve_iff_resolves_pair
#print axioms RivalCompare.resolves_pair_iff_allResolve_cells
#print axioms RivalCompare.imposes_of_lasting
#print axioms RivalCompare.lasting_of_all
#print axioms RivalCompare.exists_forgetting_class_iff
#print axioms RivalCompare.graph_obsBase_iff
#print axioms RivalCompare.maximal_insufficient_eq_agree
#print axioms RivalCompare.onlyTogether_not_describable
#print axioms RivalCompare.isUpperSet_iff_exists_sufficient
#print axioms RivalCompare.isUpperSet_iff_exists_sufficient_tests
#print axioms RivalCompare.sufficient_iff_confusedPairs
#print axioms RivalCompare.sufficient_isNone_iff_cover
#print axioms RivalCompare.sufficient_records_iff
#print axioms RivalCompare.exists_lasting_partIssue_iff_pairs
#print axioms RivalCompare.exists_lasting_partIssue_length_le
#print axioms RivalCompare.needed_iff_cells
#print axioms RivalCompare.rneeded_graph_iff
#print axioms RivalCompare.graph_obsExcludes_iff
#print axioms RivalCompare.greedy_exists_sufficient_append
#print axioms RivalCompare.greedy_length_le_of_sufficient
#print axioms RivalCompare.pExcludes_iff_forall_obs
#print axioms RivalCompare.graph_obs_eq_pair
#print axioms RivalCompare.allBut_kWitnessed_iff
#print axioms RivalCompare.settleableOn_of_recurs
#print axioms RivalCompare.exists_report_zero_iff_cover
#print axioms RivalCompare.insert_criterion_needs_new
#print axioms RivalCompare.residue_le_iff
#print axioms RivalCompare.settleable_iff_no_obstruction
#print axioms RivalCompare.residue_eq_zero_iff
#print axioms RivalCompare.resolves_iff_hits
#print axioms RivalCompare.forall_not_settleableFrom_iff
#print axioms RivalCompare.allResolve_withSilence_iff
#print axioms RivalCompare.shared_polarity
#print axioms RivalCompare.restrictions_decided_iff
#print axioms RivalCompare.perResponse_eq_obstruction
#print axioms RivalCompare.hull_does_not_update
#print axioms RivalCompare.mentionSome_down
#print axioms RivalCompare.covered_not_preserved
#print axioms RivalCompare.settleable_iff_exists_splitOnRoute
#print axioms RivalCompare.not_settleable_indicators
#print axioms RivalCompare.duplicated_settleable_one_iff
#print axioms Rival.gather
#print axioms Rival.gather_labels
#print axioms Rival.survives
#print axioms Rival.short_list
#print axioms Rival.one_or_two_reports
#print axioms Rival.choosing_helps
#print axioms Rival.Sys.list_of_pairs
#print axioms Rival.right_iff_can
#print axioms Rival.never_iff
#print axioms Rival.allBut_arity
#print axioms Rival.bound_not_finite
#print axioms Rival.upper_iff_answers
#print axioms Rival.triple_not_demand
#print axioms Rival.demand_iff_pairs
#print axioms Rival.sat_pairs
#print axioms Rival.names_lost
