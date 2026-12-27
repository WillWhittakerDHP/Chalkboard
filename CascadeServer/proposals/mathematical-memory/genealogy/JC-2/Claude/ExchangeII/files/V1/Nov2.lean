import B2New
import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Support.Resolution.ObstructionCatalogue
/-! B2's consequences 2 and 3 from theorems the corpus already has. -/
set_option autoImplicit false
namespace N2
open Cascade.Settling Inquiry.Resolution Cascade.Support Cascade.Inquiry.DisturbingTests.AdaptivePlans
/-- `survives` in the corpus's words: its central criterion, then a count. -/
theorem survives' {X Y ι O P : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (J : Finset ι) (base : Set X) (prem : P → X → Prop)
    (G : Set P) (m : ℕ) : (∀ L ⊆ G, L.encard ≤ m → ∃ n, Settleable R t ↑J n (fam base prem (G \ L))) ↔
      ∀ K ⊆ base, K.Nonempty → Inseparable t ↑J K → K ∉ mentionSome R → (m : ℕ∞) < {p | p ∈ G ∧ ∃ x ∈ K, ¬ prem p x}.encard := by
  simp only [settleable_iff_no_obstruction]
  constructor
  · intro h K hK hne hs hn; by_contra hm
    exact hn (h {p | p ∈ G ∧ ∃ x ∈ K, ¬ prem p x} (fun p hp => hp.1) (not_lt.1 hm) K (fun x hx => ⟨hK hx, fun p hp => by_contra fun c => hp.2 ⟨hp.1, x, hx, c⟩⟩) hne hs)
  · intro h L _ hm K hK hne hs; by_contra hn
    refine absurd (h K (fun x hx => (hK hx).1) hne hs hn) (not_lt.2 ((Set.encard_le_encard ?_).trans hm))
    rintro p ⟨hp, x, hx, c⟩; by_contra hL; exact c ((hK hx).2 p ⟨hp, hL⟩)
/-- `gather_labels`, (b) to (a): the corpus's `exists_list_of_never_lost` on the sets of at most `k` starts, `KWitnessed`, `Preserved`. -/
theorem gather' {X E Y : Type} [Finite X] {M : Model X E Y} {I : Issue X} (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) (hp : Preserved M.effect I) {k : ℕ}
    (hk : Cascade.Inquiry.Issues.ObstructionBreaking.KWitnessed k I)
    (h : ∀ K : Set X, K.encard ≤ k → ∃ v : List E, ∀ L ⊆ K, (∀ x ∈ L, ∀ y ∈ L, M.run (preset v) x = M.run (preset v) y) → M.final v '' L ∈ I) :
    ∃ w : List E, ∀ L : Set X, (∀ x ∈ L, ∀ y ∈ L, M.run (preset w) x = M.run (preset w) y) → M.final w '' L ∈ I := by
  obtain ⟨w, -, hw⟩ := exists_list_of_never_lost (n := ⊤) (S := {K : Set X | K.encard ≤ k})
    (good := fun w K => ∀ L ⊆ K, (∀ x ∈ L, ∀ y ∈ L, M.run (preset w) x = M.run (preset w) y) → M.final w '' L ∈ I)
    (fun w v K hg L hL o => by
      have := hp.after v _ (hg L hL fun x hx y hy => (M.run_append_eq_iff.1 (o x hx y hy)).1)
      rw [Set.image_image] at this
      exact (Set.image_congr fun x _ => M.final_append w v x) ▸ this)
    (Set.toFinite _) fun w K hK => by
      obtain ⟨v, hv⟩ := h (M.final w '' K) ((Set.encard_image_le _ _).trans hK)
      refine ⟨v, le_top, fun L hL o => ?_⟩
      have := hv (M.final w '' L) (Set.image_mono hL) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (M.run_append_eq_iff.1 (o x hx y hy)).2)
      rw [Set.image_image] at this
      exact (Set.image_congr fun x _ => M.final_append w v x) ▸ this
  refine ⟨w, fun L o => hk _ fun T hT hc => ?_⟩
  obtain ⟨T', hT', rfl, hc'⟩ : ∃ T' ⊆ L, M.final w '' T' = T ∧ T'.encard ≤ k := by
    choose! g hg using fun x (hx : x ∈ T) => hT hx
    refine ⟨g '' T, by rintro _ ⟨x, hx, rfl⟩; exact (hg x hx).1, ?_, (Set.encard_image_le _ _).trans hc⟩
    rw [Set.image_image]; ext x
    exact ⟨by rintro ⟨y, hy, e⟩; exact ((hg y hy).2.symm.trans e) ▸ hy, fun hx => ⟨x, hx, (hg x hx).2⟩⟩
  exact hw _ hc' _ subset_rfl fun x hx y hy => o x (hT' hx) y (hT' hy)
end N2
#print axioms N2.survives'
#print axioms N2.gather'
