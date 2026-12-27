import Adapters

/-! # Consequences this edition made natural, and small checks of what the account reaches. -/

set_option autoImplicit false

namespace B3.New

open Cascade Cascade.Support Cascade.Withdrawal
open _root_.Inquiry.Resolution (Issue mentionSome partIssue)
open Cascade.Choice.Transversal Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X A E Y ι O : Type}

/-- N1. -/
theorem list_settles_what_lasts {D : Model X E Y} {F : Finset X} {f : X → A} (hcl : ∀ e, ∀ x ∈ F, D.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ v, D.run (preset v) x = D.run (preset v) y →
      ∀ u, f (D.final u (D.final v x)) = f (D.final u (D.final v y))) :
    ∃ w : List E, w.length ≤ (F.card - 1) * F.card.choose 2 ∧
      ∀ x ∈ F, ∀ y ∈ F, D.run (preset w) x = D.run (preset w) y →
        ∀ u, f (D.final u (D.final w x)) = f (D.final u (D.final w y)) :=
  (exists_list_parted hcl fun x hx y hy => exists_parted (h x hx y hy)).imp fun _ hw =>
    ⟨hw.1, fun x hx y hy hr u => congrArg Prod.snd (congrFun (hw.2 x hx y hy hr) u)⟩

/-- N2.  Adaptive examinations; `asks` is the course of tests and `run` the readings along it. -/
theorem adaptive_survives_any_loss_iff {D : Model X E Y} (q : X → A) (t : Tree E Y) (F : Set X) (r : ℕ∞) :
    (∀ L : Set E, L.encard ≤ r → ∀ x ∈ F, ∀ y ∈ F, seen D L t x = seen D L t y → q x = q y) ↔
      ∀ x ∈ F, ∀ y ∈ F, q x ≠ q y → D.asks t x ≠ D.asks t y ∨
        r < {e | ∃ n : ℕ, (D.asks t x)[n]? = some e ∧ (D.run t x)[n]? ≠ (D.run t y)[n]?}.encard := by
  constructor
  · intro h x hx y hy hq
    by_contra hc
    push Not at hc
    exact hq (h _ hc.2 x hx y hy ((seen_iff D).2 ⟨hc.1, fun n e he hn => by_contra fun hr => hn ⟨n, he, hr⟩⟩))
  · intro h L hL x hx y hy hs
    by_contra hq
    obtain ⟨h1, h2⟩ := (seen_iff D).1 hs
    refine (h x hx y hy hq).elim (· h1) fun hr => hr.not_ge ((Set.encard_le_encard ?_).trans hL)
    rintro e ⟨n, he, hne⟩
    exact by_contra fun hn => hne (h2 n e he hn)

/-- The case of a fixed battery, for any question. -/
theorem survives_any_loss_iff {I : Issue X} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) (t : ι → X → O) (J : Set ι)
    (Γ : Set X) (r : ℕ∞) : (∀ L : Set ι, L.encard ≤ r → Sufficient I t (J \ L) Γ) ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ I → r < {i | i ∈ J ∧ ∃ x ∈ S, ∃ y ∈ S, t i x ≠ t i y}.encard := by
  simp only [sufficient_iff, battery_iff_breaks hI]
  constructor
  · intro h S hS hne hn
    by_contra hr
    obtain ⟨i, hi, hb⟩ := h _ (not_lt.1 hr) S hS hne hn
    exact hi.2 ⟨hi.1, hb⟩
  · intro h L hL S hS hne hn
    by_contra hc
    push Not at hc
    refine (h S hS hne hn).not_ge ((Set.encard_le_encard ?_).trans hL)
    rintro i ⟨hi, x, hx, y, hy, hxy⟩
    exact by_contra fun hiL => hxy (hc i ⟨hi, hiL⟩ x hx y hy)

namespace Choice
/-- Three bits, read without disturbance; read the first, then the second or the third according to it. -/
def D : Model (Bool × Bool × Bool) (Fin 3) Bool := ⟨fun i x => ![x.1, x.2.1, x.2.2] i, fun _ x => x⟩
def σ : Tree (Fin 3) Bool := .ask 0 fun a => .ask (if a then 1 else 2) fun _ => .done ()

/-- The choice of a test is evidence: with the first reading lost the record still tells the first bit, though at no
situation do the two readings that tests 1 and 2 would give. -/
theorem choice_is_evidence : (∀ x y, seen D {0} σ x = seen D {0} σ y → x.1 = y.1) ∧
    ∀ x, fam Set.univ (facts D.read x) {1, 2} ∉ partIssue (fun x : Bool × Bool × Bool => x.1) := by
  refine ⟨fun x y h => ?_, fun x h => ?_⟩
  · have := ((seen_iff D).1 h).1
    clear h
    revert x y
    decide
  · have := (resolved_at (S := fam Set.univ (facts D.read x) {1, 2}) (x := x) ⟨trivial, fun _ _ => rfl⟩).1 h (!x.1, x.2)
      ⟨trivial, by rintro i (rfl | rfl) <;> rfl⟩
    simp at this
end Choice

/-- N3.  `P` lists the smallest unresolved groups in `Γ`; a test covers the groups it divides. -/
theorem greedy_for_any_question {I : Issue X} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) (h0 : ∅ ∈ I) {t : ι → X → O}
    {Γ : Set X} {P : Finset (Set X)} (hP : ∀ K, K ∈ P ↔ K ⊆ Γ ∧ Blocks I K) {l : List ι}
    (hl : Greedy (fun i => {K | ∃ x ∈ K, ∃ y ∈ K, t i x ≠ t i y}) P l) {B : Finset ι} (hB : Sufficient I t B Γ) :
    (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card :=
  greedy_length hl fun K hK => by
    obtain ⟨hK, hb⟩ := (hP K).1 hK
    exact (battery_iff_breaks hI t B Γ).1 hB K hK (Set.nonempty_iff_ne_empty.2 fun h => hb.1 (h ▸ h0)) hb.1

/-! ## Checks -/

/-- Capability 4 on finite families. -/
theorem unresolved_iff_block {I : Issue X} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) {T : Set X} (hT : T.Finite) :
    T ∉ I ↔ ∃ S ⊆ T, Blocks I S := ⟨exists_block hT, fun ⟨S, hS, hb⟩ h => hb.1 (hI T S hS h)⟩

/-- Capabilities 5 and 6: three situations, responses "not this one"; every two share a response, all three none. -/
theorem triangle : (∀ x y : Fin 3, ({x, y} : Set (Fin 3)) ∈ mentionSome (fun m a : Fin 3 => a ≠ m)) ∧
    Set.univ ∉ mentionSome (fun m a : Fin 3 => a ≠ m) ∧
    ¬ ∃ (B : Type) (q : Fin 3 → B), partIssue q = mentionSome (fun m a : Fin 3 => a ≠ m) := by
  have h2 : ∀ x y : Fin 3, ({x, y} : Set (Fin 3)) ∈ mentionSome (fun m a : Fin 3 => a ≠ m) := fun x y => by
    obtain ⟨a, h1, h2⟩ : ∃ a : Fin 3, a ≠ x ∧ a ≠ y := by revert x y; decide
    exact ⟨a, by rintro m (rfl | rfl) <;> assumption⟩
  have h3 : Set.univ ∉ mentionSome (fun m a : Fin 3 => a ≠ m) := fun ⟨a, h⟩ => h a trivial rfl
  refine ⟨h2, h3, fun ⟨B, q, hq⟩ => h3 ?_⟩
  have : Nonempty B := ⟨q 0⟩
  rw [← hq]
  exact resolved_iff_alike.2 fun x _ y _ => by
    have h : ({x, y} : Set (Fin 3)) ∈ partIssue q := hq ▸ h2 x y
    exact resolved_iff_alike.1 h x (.inl rfl) y (.inr rfl)

/-- Capability 7: "name a number at least as large" on all numbers is unresolved and has no block; so finiteness in
`unresolved_iff_block` is needed. -/
theorem no_block : Set.univ ∉ mentionSome (fun m a : ℕ => m ≤ a) ∧
    ¬ ∃ S : Set ℕ, Blocks (mentionSome fun m a : ℕ => m ≤ a) S := by
  have key (S : Set ℕ) : S ∈ mentionSome (fun m a : ℕ => m ≤ a) ↔ BddAbove S := Iff.rfl
  refine ⟨fun ⟨a, h⟩ => absurd (h (a + 1) trivial) (by simp), fun ⟨S, hS, hs⟩ => hS ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, fun _ h => h.elim⟩
  · have h := hs (S \ {x}) ⟨Set.sdiff_subset, fun h => (h hx).2 rfl⟩
    rw [key] at h ⊢
    refine (h.insert x).mono fun y hy => ?_
    by_cases e : y = x
    exacts [.inl e, .inr ⟨hy, e⟩]

end B3.New

#print axioms B3.New.list_settles_what_lasts
#print axioms B3.New.survives_any_loss_iff
#print axioms B3.New.adaptive_survives_any_loss_iff
#print axioms B3.New.Choice.choice_is_evidence
#print axioms B3.New.greedy_for_any_question
#print axioms B3.New.triangle
#print axioms B3.New.no_block
#print axioms B3.New.unresolved_iff_block
