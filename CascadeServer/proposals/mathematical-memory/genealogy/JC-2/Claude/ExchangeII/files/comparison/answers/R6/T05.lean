import Mathlib

set_option autoImplicit false

namespace Task

theorem goal {E T : Type} [LinearOrder T] (adm : E → T) {τ τ' : T} (h : τ ≤ τ') (l : List E) :
    l.filter (adm · ≤ τ') = l.filter (adm · ≤ τ) ++ l.filter (fun e => τ < adm e ∧ adm e ≤ τ') ↔
      l.Pairwise fun x y => adm y ≤ τ → ¬ (τ < adm x ∧ adm x ≤ τ') := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons]
    by_cases h1 : adm a ≤ τ
    · have h2 : adm a ≤ τ' := h1.trans h
      have h3 : ¬ (τ < adm a ∧ adm a ≤ τ') := fun c => not_le.2 c.1 h1
      rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_pos (by simpa using h1),
        List.filter_cons_of_neg (by simpa using h3), List.cons_append, List.cons.injEq]
      simp only [true_and]
      rw [ih]
      exact ⟨fun c => ⟨fun _ _ _ => h3, c⟩, fun c => c.2⟩
    · by_cases h2 : adm a ≤ τ'
      · have h3 : τ < adm a ∧ adm a ≤ τ' := ⟨not_le.1 h1, h2⟩
        rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_pos (by simpa using h3)]
        constructor
        · intro e
          have h4 : l.filter (adm · ≤ τ) = [] := by
            cases hl : l.filter (adm · ≤ τ) with
            | nil => rfl
            | cons b m =>
              rw [hl] at e
              have hb : b ∈ l.filter (adm · ≤ τ) := by rw [hl]; simp
              have := (List.mem_filter.1 hb).2
              simp only [decide_eq_true_eq] at this
              rw [List.cons_append, List.cons.injEq] at e
              exact absurd (e.1 ▸ this) h1
          rw [h4, List.nil_append, List.cons.injEq] at e
          refine ⟨fun y hy hyt => ?_, ih.1 (by rw [h4, List.nil_append]; exact e.2)⟩
          have : y ∈ l.filter (adm · ≤ τ) := List.mem_filter.2 ⟨hy, by simpa using hyt⟩
          rw [h4] at this; simp at this
        · rintro ⟨c1, c2⟩
          have h4 : l.filter (adm · ≤ τ) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy
            simp only [decide_eq_true_eq]
            exact fun hyt => c1 y hy hyt h3
          have e := ih.2 c2
          rw [h4, List.nil_append] at e ⊢
          rw [e]
      · have h3 : ¬ (τ < adm a ∧ adm a ≤ τ') := fun c => h2 c.2
        rw [List.filter_cons_of_neg (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_neg (by simpa using h3)]
        rw [ih]
        exact ⟨fun c => ⟨fun _ _ _ => h3, c⟩, fun c => c.2⟩

end Task
#print axioms Task.goal
