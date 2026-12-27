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
  constructor
  · intro h x hx y hy hxy
    by_contra hf
    refine h {x, y} ⟨⟨Set.pair_subset hx hy, ?_, ?_⟩, ?_⟩ trivial
    · rintro ⟨b, hb⟩
      exact hf ((hb x (by simp)).trans (hb y (by simp)).symm)
    · intro T hT
      obtain ⟨hs, hn⟩ := hT
      by_cases h1 : x ∈ T
      · refine ⟨f x, fun z hz => ?_⟩
        rcases hs hz with rfl | rfl
        · rfl
        · exact (hn (Set.pair_subset h1 hz)).elim
      · refine ⟨f y, fun z hz => ?_⟩
        rcases hs hz with rfl | rfl
        · exact absurd hz h1
        · rfl
    · intro i hi
      rintro _ (rfl | rfl) _ (rfl | rfl)
      exacts [rfl, hxy i hi, (hxy i hi).symm, rfl]
  · rintro h O ⟨⟨hO, hn, -⟩, hc⟩ -
    refine hn ?_
    rcases O.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨Classical.arbitrary γ, by simp⟩
    · exact ⟨f y, fun x hx => h x (hO hx) y (hO hy) fun i hi => hc i hi x hx y hy⟩

end Task
