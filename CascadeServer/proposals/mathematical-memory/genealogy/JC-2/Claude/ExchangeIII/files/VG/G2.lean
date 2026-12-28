import VG2
/-! Verifier: `G2.blind` asks `n - 1` of every operation. `n - m` is enough (`m` the least size of an image), and only of operations that merge. -/
set_option autoImplicit false
namespace VG.Two
open Acts Successor G2
variable {E X : Type} {eff : E → X → X}

theorem final_of_least [DecidableEq X] {F : Finset X} {w : List E}
    (h : ∀ u, (F.image (after eff w)).card ≤ (F.image (after eff (w ++ u))).card) : Final eff F w := by
  intro x hx y hy hne u hu
  have e : F.image (after eff (w ++ u)) = (F.image (after eff w)).image (after eff u) := by
    rw [Finset.image_image]; exact Finset.image_congr fun x _ => after_append _ _ _
  have := h u
  rw [e] at this
  exact hne (Finset.card_image_iff.1 (le_antisymm Finset.card_image_le this)
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)) hu)

theorem blind_sharper [DecidableEq X] [DecidableEq E] {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) {m : ℕ}
    (hm : ∀ u : List E, m ≤ (F.image (after eff u)).card) {w : List E}
    (hw : ∀ e, ¬ Set.InjOn (eff e) F → F.card - m ≤ w.count e) : Final eff F w := by
  by_cases h : ∀ e, Set.InjOn (eff e) (F.image (after eff w) : Finset X)
  · exact final_of_single hF hL h
  push Not at h
  obtain ⟨e, he⟩ := h
  have ne : ¬ Set.InjOn (eff e) F := fun k => he (k.mono (Finset.coe_subset.2 (Finset.image_subset_iff.2 fun x hx => mem_after hF w hx)))
  have c := (count_or_inj hF hL e w).resolve_right he
  have := hw e ne
  have mF : m ≤ F.card := (hm []).trans Finset.card_image_le
  exact final_of_least fun u => le_trans (by omega) (hm (w ++ u))

/-- The authors' `blind` is the case `m = 1`. -/
example [DecidableEq X] [DecidableEq E] {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hL : Later eff F) {w : List E}
    (hw : ∀ e, F.card - 1 ≤ w.count e) : Final eff F w := by
  obtain rfl | hn := F.eq_empty_or_nonempty
  · intro x hx; simp at hx
  · exact blind_sharper hF hL (fun u => Finset.card_pos.2 (hn.image _)) fun e _ => hw e
end VG.Two
#print axioms VG.Two.blind_sharper
