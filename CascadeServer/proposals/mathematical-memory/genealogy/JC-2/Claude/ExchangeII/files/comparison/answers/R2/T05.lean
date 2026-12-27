import Mathlib

set_option autoImplicit false

namespace Task

theorem goal {E T : Type} [LinearOrder T] (adm : E → T) {τ τ' : T} (h : τ ≤ τ') (l : List E) :
    l.filter (adm · ≤ τ') = l.filter (adm · ≤ τ) ++ l.filter (fun e => τ < adm e ∧ adm e ≤ τ') ↔
      l.Pairwise fun x y => adm y ≤ τ → ¬ (τ < adm x ∧ adm x ≤ τ') := by
  have h1 : ∀ l : List E, (l.filter (fun e => decide (τ < adm e ∧ adm e ≤ τ'))).filter (adm · ≤ τ) = [] := by
    intro l; simp +contextual [List.filter_eq_nil_iff]
  induction l with
  | nil => simp
  | cons a l ih =>
    refine Iff.trans ?_ (List.pairwise_cons.trans (and_congr_right fun _ => ih.symm)).symm
    by_cases ha : adm a ≤ τ
    · have h2 := ha.trans h
      simp [ha, h2, not_lt.2 ha]
    · by_cases h2 : adm a ≤ τ'
      · have h3 := not_le.1 ha
        simp only [List.filter_cons, ha, h2, h3, decide_true, decide_false, if_true, and_self, not_true_eq_false, imp_false, Bool.false_eq_true, if_false]
        constructor
        · intro he
          have key : ∀ y ∈ l, ¬ adm y ≤ τ := by
            cases hf : l.filter (adm · ≤ τ) with
            | nil => intro y hy hy'; simpa [hf] using (List.mem_filter (p := (adm · ≤ τ))).2 ⟨hy, by simpa using hy'⟩
            | cons b m =>
              rw [hf, List.cons_append] at he
              have hb : b ∈ l.filter (adm · ≤ τ) := by rw [hf]; simp
              have := (List.cons.inj he).1
              subst this
              exact absurd (by simpa using (List.mem_filter.1 hb).2) ha
          refine ⟨key, ?_⟩
          have hf : l.filter (adm · ≤ τ) = [] := by
            simp only [List.filter_eq_nil_iff, decide_eq_true_eq]; exact key
          rw [hf, List.nil_append] at he ⊢
          exact (List.cons.inj he).2
        · rintro ⟨key, he⟩
          have hf : l.filter (adm · ≤ τ) = [] := by
            simp only [List.filter_eq_nil_iff, decide_eq_true_eq]; exact key
          rw [he, hf]; rfl
      · have h3 := not_le.1 ha
        simp only [List.filter_cons, ha, h2, h3, decide_false, and_false, false_and, not_false_eq_true, implies_true, true_and, Bool.false_eq_true, if_false]

end Task

#print axioms Task.goal
