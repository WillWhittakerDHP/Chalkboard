import Mathlib

set_option autoImplicit false

namespace Task

theorem goal {E T : Type} [LinearOrder T] (adm : E → T) {τ τ' : T} (h : τ ≤ τ') (l : List E) :
    l.filter (adm · ≤ τ') = l.filter (adm · ≤ τ) ++ l.filter (fun e => τ < adm e ∧ adm e ≤ τ') ↔
      l.Pairwise fun x y => adm y ≤ τ → ¬ (τ < adm x ∧ adm x ≤ τ') := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons, ← ih]
    by_cases h1 : adm a ≤ τ
    · have h2 : adm a ≤ τ' := le_trans h1 h
      have h3 : ¬ (τ < adm a ∧ adm a ≤ τ') := fun c => absurd h1 (not_le.2 c.1)
      rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_pos (by simpa using h1),
        List.filter_cons_of_neg (by simpa using h3), List.cons_append]
      constructor
      · intro e
        exact ⟨fun _ _ _ => h3, (List.cons.inj e).2⟩
      · intro e; rw [e.2]
    · by_cases h2 : adm a ≤ τ'
      · have h3 : τ < adm a ∧ adm a ≤ τ' := ⟨not_le.1 h1, h2⟩
        rw [List.filter_cons_of_pos (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_pos (by simpa using h3)]
        constructor
        · intro e
          have hnil : l.filter (adm · ≤ τ) = [] := by
            cases hf : l.filter (adm · ≤ τ) with
            | nil => rfl
            | cons b t =>
              rw [hf] at e
              have hb : b ∈ l.filter (adm · ≤ τ) := by rw [hf]; simp
              have : adm b ≤ τ := by simpa using (List.mem_filter.1 hb).2
              have eab : a = b := (List.cons.inj e).1
              exact absurd (eab ▸ this) h1
          refine ⟨fun y hy hyt => ?_, ?_⟩
          · have : y ∈ l.filter (adm · ≤ τ) := List.mem_filter.2 ⟨hy, by simpa using hyt⟩
            rw [hnil] at this; simp at this
          · rw [hnil] at e ⊢
            exact (List.cons.inj e).2
        · rintro ⟨hy, e⟩
          have hnil : l.filter (adm · ≤ τ) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hyl c
            exact hy y hyl (by simpa using c) h3
          rw [hnil] at e ⊢
          simp only [List.nil_append] at e ⊢
          rw [e]
      · have h3 : ¬ (τ < adm a ∧ adm a ≤ τ') := fun c => h2 c.2
        rw [List.filter_cons_of_neg (by simpa using h2), List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_neg (by simpa using h3)]
        exact ⟨fun e => ⟨fun _ _ _ => h3, e⟩, fun e => e.2⟩

end Task
