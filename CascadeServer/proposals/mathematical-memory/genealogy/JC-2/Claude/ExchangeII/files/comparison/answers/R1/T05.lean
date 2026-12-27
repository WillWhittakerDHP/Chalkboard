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
    · have h2 : adm a ≤ τ' := h1.trans h
      have h3 : ¬ τ < adm a := not_lt.2 h1
      simp [List.filter_cons, h1, h2, h3]
    · have h3 : τ < adm a := not_le.1 h1
      by_cases h2 : adm a ≤ τ'
      · simp only [List.filter_cons, h1, h2, h3, decide_true, decide_false, if_true, and_self, Bool.false_eq_true, if_false]
        constructor
        · intro he
          have hn : l.filter (adm · ≤ τ) = [] := by
            cases hl : l.filter (adm · ≤ τ) with
            | nil => rfl
            | cons b m =>
              rw [hl] at he
              simp only [List.cons_append, List.cons.injEq] at he
              have : b ∈ l.filter (adm · ≤ τ) := by rw [hl]; simp
              have := (List.mem_filter.1 this).2
              rw [← he.1] at this
              simp [h1] at this
          rw [hn] at he ⊢
          refine ⟨fun b hb hb' => ?_, by simpa using he⟩
          have := List.filter_eq_nil_iff.1 hn b hb
          simp [hb'] at this
        · rintro ⟨hn, he⟩
          have hn' : l.filter (adm · ≤ τ) = [] := List.filter_eq_nil_iff.2 fun b hb hb' =>
            hn b hb (by simpa using hb') trivial
          rw [hn'] at he ⊢
          rw [he]; simp
      · simp [List.filter_cons, h1, h2]

end Task
