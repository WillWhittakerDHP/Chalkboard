import Lean
import Compare2
import Further
open Lean
partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: r, s => if s.contains n then reach env r s else match env.find? n with
    | none => reach env r (s.insert n)
    | some c => reach env (c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList)) ++ r) (s.insert n)
run_cmd do
  let env ← getEnv
  for n in [`Acts.not_cov_iff,`Acts.cov_iff_exists,`Acts.CovIn.follow,`Acts.CovIn.seq,`Acts.mem_iff_least,`Acts.mem_answers_reply,`Acts.mem_told,`Acts.least_told,`Acts.down_iff_answers,`Acts.shows_iff_post,`Acts.shows_next,`Acts.shows_noticing,`Acts.shows_joint_iff,`Acts.standing_mem_iff,`Acts.exists_winIn_look_iff,`Acts.not_cov_of_common,`Acts.Plan.winIn_iff,`Acts.Plan.leads_look_iff,`Acts.card_le_of_indicators,`Acts.exists_list,`Acts.lasting_blindly,`Acts.Plan.leads_exact_iff,`Acts.Plan.trace_eq_of_readings,`Acts.Plan.unseen,`Acts.exists_enough_card,`Acts.list_of_win,`Acts.must_do,`Acts.choosing_beats_lists] do
    IO.println s!"{n}: act {(reach env [n] {}).contains `Acts.Act}"
