import CascadeMemory.Organization.Redescription.JointRefutation
import CascadeMemory.Organization.Redescription.JointLimits

/-!
# The refutation criterion without sound coarse containment

`not_jointConservative_iff` fails when `Pc.struct = true` is dropped: the coarsening `JointLimits.OpenWhole.K'` is not
jointly conservative and no stage refutes it.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.JointLimits.OpenWhole

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint
open Cascade.Form.Pres (realizes_iff)

theorem not_refuted (n : ℕ) : ¬ Refuted P (Pc [(1, 2), (2, 5), (5, 6)]) n := by
  rintro ⟨o, e, hc, hn, h⟩
  have hG := (completesB_iff _ _).1 hc
  obtain ⟨H, hH, hd⟩ := profile_without_struct.1 _ hG
  exact h ((realizes_iff _ _ n hn).1 ⟨H, hH, fun x hx y hy => by rw [distB_eq hG]; exact hd x hx y hy⟩)

theorem not_forall_not_jointConservative_iff :
    ¬ ∀ {P Pc : Pres} (K : Coarsening P Pc), ¬ JointConservative K ↔ ∃ n, Refuted P Pc n := fun h => by
  obtain ⟨n, hn⟩ := (h K').1 profile_without_struct.2
  exact not_refuted n hn

end Cascade.Organization.Redescription.JointLimits.OpenWhole
