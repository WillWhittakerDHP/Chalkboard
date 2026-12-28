import RC
open Classical
namespace RC
variable {S A O I : Type*} {D : Device S A O}
def LocalPower (D : Device S A O) : Prop :=
  ∀ v, (∃ x, run D v x = x) → ∀ C : Finset S, ∃ k : ℕ,
    ∀ s ∈ C, (run D v)^[k+1] ((run D v)^[k+1] s) = (run D v)^[k+1] s
theorem return_local (lp : LocalPower D) (hM : NoMerge D) (hU : Undoable D) (n : ℕ) :
    ∀ (C : Finset I) (f : I → S) (u : List A), C.card ≤ n →
      (∀ x ∈ C, ∀ y ∈ C, tr D u (f x) = tr D u (f y)) →
      Forces D (Returned f) C (fun y => run D u (f y)) := by
  induction n with
  | zero =>
    intro C f u hc _
    have : C = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this; exact .done fun x hx => absurd hx (Finset.notMem_empty x)
  | succ n ih =>
    intro C f u hc htr
    rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact .done fun x hx => absurd hx (Finset.notMem_empty x)
    obtain ⟨w, hw⟩ := hU.word u (f x)
    obtain ⟨k, hk⟩ := lp (u ++ w) ⟨f x, by rw [run_append]; exact hw⟩ (C.image f)
    set V := rep (u ++ w) (k+1) with hV
    have hVx : run D V (f x) = f x := by
      rw [hV, run_rep]
      exact Function.iterate_fixed (by rw [run_append]; exact hw) _
    -- the word performed: the rest of `V`, then `V`
    set L := w ++ rep (u ++ w) k ++ V with hL
    have hLV : u ++ L = V ++ V := by simp [hL, hV, rep]
    refine Forces.word L ⟨x, hx⟩ fun z hz => ?_
    set C' := cell D C (fun y => run D u (f y)) L z with hC'
    have hsub : C' ⊆ C := Finset.filter_subset _ _
    have htr' : ∀ y ∈ C', ∀ y' ∈ C', tr D (u ++ L) (f y) = tr D (u ++ L) (f y') := by
      intro y hy y' hy'
      have h1 := mem_cell.1 hy; have h2 := mem_cell.1 hy'
      exact (tr_append_iff D u L _ _).2 ⟨htr _ h1.1 _ h2.1, h1.2.trans h2.2.symm⟩
    by_cases hxC : x ∈ C'
    · refine .done fun y hy => ?_
      have h := htr' y hy x hxC
      change run D L (run D u (f y)) = f y
      rw [← run_append, hLV, run_append]
      rw [hLV, tr_append_iff, hVx] at h
      have h3 : tr D V (run D V (f y)) = tr D V (f y) := h.2.trans h.1.symm
      have h4 : run D V (run D V (f y)) = run D V (f y) := by
        simp only [hV, run_rep]; exact hk _ (Finset.mem_image_of_mem f (hsub hy))
      rw [h4]; exact hM.word V h3 h4
    · have hlt : C'.card < C.card :=
        Finset.card_lt_card ⟨hsub, fun h => hxC (h hx)⟩
      have := ih C' f (u ++ L) (by omega) htr'
      simpa only [run_append] using this

theorem nothing_lost_local (lp : LocalPower D) :
    List.TFAE [NothingLost D, NothingLostEver D, NoMerge D ∧ Undoable D] := by
  tfae_have 3 → 2 := by
    rintro ⟨hM, hU⟩ C f G hG h u x hx
    have hr := return_local lp hM hU _ (cell D C f u x) f u le_rfl (by
      intro y hy z hz; exact (mem_cell.1 hy).2.trans (mem_cell.1 hz).2.symm)
    exact hr.bind fun C' f' hs hr' => h.mono hG _ _ (hs.trans (Finset.filter_subset _ _)) hr'
  tfae_have 2 → 1 := fun h C f G hG hF a x hx => h C f G hG hF [a] x hx
  tfae_have 1 → 3 := by
    intro h
    refine ⟨fun a s t hr hm => ?_, fun a s => ?_⟩
    · have := h {s, t} id _ (returned_her id) (.done fun _ _ => rfl) a s (by simp)
      have ht : t ∈ cell D {s, t} id [a] s := mem_cell.2 ⟨by simp, by simp [tr, hr]⟩
      have hs : s ∈ cell D {s, t} id [a] s := mem_cell.2 ⟨by simp, rfl⟩
      obtain ⟨w, hw⟩ := this.play s hs
      have h1 := hw s (mem_cell.2 ⟨hs, rfl⟩)
      have h2 := hw t (mem_cell.2 ⟨ht, by simp [hm]⟩)
      simp only [id] at h1 h2
      rw [← h1, ← h2, hm]
    · have := h {s} id _ (returned_her id) (.done fun _ _ => rfl) a s (by simp)
      obtain ⟨w, hw⟩ := this.play s (mem_cell.2 ⟨by simp, rfl⟩)
      exact ⟨w, hw s (mem_cell.2 ⟨mem_cell.2 ⟨by simp, rfl⟩, rfl⟩)⟩
  tfae_finish


#print axioms nothing_lost_local
end RC
