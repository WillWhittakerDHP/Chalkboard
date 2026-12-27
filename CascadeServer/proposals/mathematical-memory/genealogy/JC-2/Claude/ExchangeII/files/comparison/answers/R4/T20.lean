import CascadeMemory.Support.Resolution.ObstructionCatalogue

set_option autoImplicit false

namespace Task

open _root_.Inquiry.Resolution Cascade.Support
open Cascade.Support.Resolution.ObstructionCatalogue Cascade.Inquiry.RestrictionFutures

variable {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ}

def constAt (i : ι) (O : Set (ι → β)) : Prop := ∀ x ∈ O, ∀ y ∈ O, x i = y i

theorem goal [Nonempty γ] (J : Set ι) :
    Excludes (Obs (mentionSome (fun x b => f x = b)) D) constAt (fun _ => ()) Set.univ J ↔
      Cascade.Support.Relevance.Determines D f J := by
  have mk : ∀ x y : ι → β, f x = f y → ({x, y} : Set (ι → β)) ∈ mentionSome (fun x b => f x = b) := by
    intro x y h
    refine ⟨f x, fun z hz => ?_⟩
    rcases hz with rfl | hz
    · rfl
    · rw [Set.mem_singleton_iff.1 hz, h]
  unfold Cascade.Support.Excludes Cascade.Support.Relevance.Determines
  constructor
  · intro h x hx y hy hJ
    by_contra hne
    have hob : Cascade.Inquiry.Issues.MentionSome.IsObstruction (mentionSome (fun x b => f x = b)) ({x, y} : Set (ι → β)) := by
      refine ⟨?_, fun T hT => ?_⟩
      · rintro ⟨b, hb⟩
        exact hne ((hb x (Or.inl rfl)).trans (hb y (Or.inr rfl)).symm)
      · obtain ⟨hsub, hns⟩ := hT
        by_cases hxT : x ∈ T
        · have hyT : y ∉ T := fun hyT => hns (by
            rintro z (rfl | hz)
            · exact hxT
            · rw [Set.mem_singleton_iff.1 hz]; exact hyT)
          refine ⟨f x, fun z hz => ?_⟩
          rcases hsub hz with rfl | h'
          · rfl
          · exact absurd (Set.mem_singleton_iff.1 h' ▸ hz) hyT
        · refine ⟨f y, fun z hz => ?_⟩
          rcases hsub hz with rfl | h'
          · exact absurd hz hxT
          · rw [Set.mem_singleton_iff.1 h']
    refine h {x, y} ⟨⟨?_, hob⟩, fun i hi => ?_⟩ (Set.mem_univ _)
    · rintro z (rfl | hz)
      · exact hx
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    · rintro a ha b hb
      have e : ∀ c ∈ ({x, y} : Set (ι → β)), c i = x i := by
        rintro c (rfl | hc)
        · rfl
        · rw [Set.mem_singleton_iff.1 hc]; exact (hJ i hi).symm
      rw [e a ha, e b hb]
  · rintro h O ⟨⟨hOD, hob⟩, hc⟩ -
    apply hob.1
    rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨c⟩ := ‹Nonempty γ›
      exact ⟨c, fun _ h => h.elim⟩
    · exact ⟨f x, fun y hy => h y (hOD hy) x (hOD hx) fun i hi => hc i hi y hy x hx⟩

end Task

#print axioms Task.goal
