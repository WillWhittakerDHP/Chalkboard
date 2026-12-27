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
      simp [List.filter_cons, h1, h2, not_lt.2 h1]
    · by_cases h2 : adm a ≤ τ'
      · have h3 := not_le.1 h1
        have e1 : (a :: l).filter (adm · ≤ τ') = a :: l.filter (adm · ≤ τ') := by simp [h2]
        have e2 : (a :: l).filter (adm · ≤ τ) = l.filter (adm · ≤ τ) := by simp [h1]
        have e3 : (a :: l).filter (fun e => τ < adm e ∧ adm e ≤ τ') =
          a :: l.filter (fun e => τ < adm e ∧ adm e ≤ τ') := by simp [h2, h3]
        rw [e1, e2, e3]
        constructor
        · intro he
          have hn : l.filter (adm · ≤ τ) = [] := by
            cases hl : l.filter (adm · ≤ τ) with
            | nil => rfl
            | cons b l' =>
              rw [hl] at he
              have hb : b ∈ l.filter (adm · ≤ τ) := by rw [hl]; simp
              have : a = b := (List.cons.inj he).1
              subst this
              simp [h1] at hb
          rw [hn] at he ⊢
          refine ⟨fun b hb hb' => ?_, by simpa using he⟩
          have : b ∈ l.filter (adm · ≤ τ) := by simp [hb, hb']
          simp [hn] at this
        · rintro ⟨h4, h5⟩
          have hn : l.filter (adm · ≤ τ) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb hb'
            exact h4 b hb (by simpa using hb') ⟨h3, h2⟩
          rw [h5, hn]; simp
      · simp [List.filter_cons, h1, h2]

end Task
