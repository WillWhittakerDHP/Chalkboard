import CascadeMemory.Organization.Redescription.JointRefutation
import CascadeMemory.Organization.Redescription.JointLimits

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Joint
open Cascade.Form.Pres (realizes_iff)
open JointLimits.OpenWhole

private abbrev coarse := Pc [(1, 2), (2, 5), (5, 6)]

theorem a014_counterexample :
    coarse.struct = false ∧ ¬ JointConservative K' ∧ ¬ ∃ n, Refuted P coarse n := by
  refine ⟨by decide, profile_without_struct.2, ?_⟩
  rintro ⟨n, o, e, hc, hn, h⟩
  have hG := (coarse.completesB_iff _).1 hc
  obtain ⟨H, hH, hd⟩ := profile_without_struct.1 _ hG
  apply h
  exact (realizes_iff coarse.refs _ n hn).1 ⟨H, hH, fun x hx y hy => by
    rw [distB_eq hG, hd x hx y hy]⟩

end Cascade.Organization.Redescription
