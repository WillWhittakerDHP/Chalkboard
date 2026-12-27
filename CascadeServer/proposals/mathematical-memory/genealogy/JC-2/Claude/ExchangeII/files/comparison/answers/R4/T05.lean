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
    by_cases hp : adm a ≤ τ
    · have hp' : adm a ≤ τ' := le_trans hp h
      have hq : ¬ (τ < adm a ∧ adm a ≤ τ') := fun c => absurd hp (not_le.2 c.1)
      rw [List.filter_cons_of_pos (by simpa using hp'), List.filter_cons_of_pos (by simpa using hp),
        List.filter_cons_of_neg (by simpa using fun c => absurd hp (not_le.2 c)), List.cons_append, List.cons.injEq]
      simp only [true_and]
      rw [ih]
      exact ⟨fun x => ⟨fun _ _ _ => hq, x⟩, fun x => x.2⟩
    · by_cases hp' : adm a ≤ τ'
      · have hq : τ < adm a ∧ adm a ≤ τ' := ⟨not_le.1 hp, hp'⟩
        rw [List.filter_cons_of_pos (p := fun x => decide (adm x ≤ τ')) (by simpa using hp'),
          List.filter_cons_of_neg (p := fun x => decide (adm x ≤ τ)) (by simpa using hp),
          List.filter_cons_of_pos (p := fun x => decide (τ < adm x ∧ adm x ≤ τ')) (by simpa using hq)]
        cases hP : l.filter (adm · ≤ τ) with
        | nil =>
          have hno : ∀ y ∈ l, ¬ adm y ≤ τ := fun y hy c => by
            have := List.filter_eq_nil_iff.1 hP y hy
            exact this (decide_eq_true c)
          rw [hP] at ih
          simp only [List.nil_append] at ih ⊢
          rw [List.cons.injEq]
          simp only [true_and]
          rw [ih]
          exact ⟨fun x => ⟨fun y hy c => absurd c (hno y hy), x⟩, fun x => x.2⟩
        | cons b m =>
          have hb : b ∈ l.filter (adm · ≤ τ) := by rw [hP]; exact List.mem_cons_self
          rw [List.mem_filter] at hb
          have hbτ : adm b ≤ τ := of_decide_eq_true hb.2
          constructor
          · intro e
            rw [List.cons_append, List.cons.injEq] at e
            exact absurd (e.1 ▸ hbτ) hp
          · intro x
            exact absurd hq (x.1 b hb.1 hbτ)
      · have hq : ¬ (τ < adm a ∧ adm a ≤ τ') := fun c => hp' c.2
        rw [List.filter_cons_of_neg (by simpa using hp'), List.filter_cons_of_neg (by simpa using hp),
          List.filter_cons_of_neg (by simpa using fun c => (not_le.1 hp' |> fun d => (not_le.2 d)))]
        rw [ih]
        exact ⟨fun x => ⟨fun _ _ _ => hq, x⟩, fun x => x.2⟩

end Task

#print axioms Task.goal
