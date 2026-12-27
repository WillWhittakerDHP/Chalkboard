import Outside
import MoreUsers
import CascadeMemory.Inquiry.DisturbingTests.StrategyTraps
import CascadeMemory.ChoiceSystem.Predecessor.FiniteObstacles
/-! The recovered statements are the corpus's own, and no recovered corpus theorem is used in its recovery. -/
open Lean Cascade
example : type_of% @Inquiry.Revision.Justification.isGreatest_not_derives := @C2.isGreatest_not_derives'
example : type_of% @Inquiry.DisturbingTests.AdaptivePlans.Model.no_adaptive_iff := @C2.no_adaptive_iff'
example : type_of% @Inquiry.DisturbingTests.AdaptivePlans.Model.no_fixed_iff := @C2.no_fixed_iff'
example : type_of% @Inquiry.DisturbingTests.AdaptivePlans.Model.last_choice := @C2.last_choice'
example : type_of% @Inquiry.DisturbingTests.StrategyTraps.forall_not_wins_iff := @C2.forall_not_wins_iff'
example : type_of% @ChoiceSystem.Predecessor.notMem_lfp_toward_iff := @C2.notMem_lfp_toward_iff'
example : type_of% @ChoiceSystem.Predecessor.mem_lfp_toward_finite := @C2.mem_lfp_toward_finite'
example : type_of% @Organization.Containment.isGreatest_not_coverDerives := @C2.isGreatest_not_coverDerives'
example : type_of% @Ground.Signals.grounded_iff_derivable := @C2.grounded_iff_derivable'

partial def deps (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: r => if seen.contains n then deps env r seen else
    match env.find? n with
    | none => deps env r seen
    | some c => deps env ((c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)).toList ++ r) (seen.insert n)

run_cmd do
  let env ← getEnv
  for n in [``C2.isGreatest_not_derives', ``C2.in_diff_iff_minimal, ``C2.no_adaptive_iff', ``C2.no_fixed_iff', ``C2.last_choice',
      ``C2.forall_not_wins_iff', ``C2.settled_pair, ``C2.adaptive_pair, ``C2.notMem_lfp_toward_iff', ``C2.mem_lfp_toward_finite',
      ``C2.isGreatest_not_coverDerives', ``C2.coverDerives_meet_iff, ``C2.grounded_iff_derivable'] do
    let l := (deps env [n] {}).toList.filter fun m => (`Cascade).isPrefixOf m && match env.find? m with
      | some (.thmInfo _) => true | _ => false
    logInfo m!"{n}: corpus theorems used: {l}"
