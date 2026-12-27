import CascadeMemory.Withdrawal.Survival.IrrelevantPremises
set_option autoImplicit false
namespace D3.Q04
open Cascade.Support Cascade.Withdrawal Cascade.Withdrawal.Survival
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A} {C Y : Set P}

/-- Converse: a withdrawal keeps every support iff everything withdrawn is irrelevant. -/
theorem supports_iff : (∀ S, IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S) ↔
    ∀ p ∈ Y, ¬ Relevant base prem q X C p :=
  ⟨fun h _ hp ⟨S, hS, hpS⟩ => (((h S).2 hS).1 hpS).2 hp, withdraw_irrelevant_supports⟩

/-- Completeness says exactly that in every part of the catalogue withdrawing the premises irrelevant there keeps the
exclusion. -/
theorem minComplete_iff_irrelevant : MinComplete (Excluding base prem q X) C ↔
    ∀ T ⊆ C, Excludes base prem q X T → ∀ Y, (∀ p ∈ Y, ¬ Relevant base prem q X T p) →
      Excludes base prem q X (T \ Y) := by
  constructor
  · intro hc T hT hx Y hY
    exact (sameFuture_sdiff_of_irrelevant (hc.mono hT) hY).mem_iff.2 hx
  · intro h T hT hx
    have hR := h T hT hx {p | ¬ Relevant base prem q X T p} fun _ hp => hp
    obtain ⟨p, hp⟩ | he := (T \ {p | ¬ Relevant base prem q X T p}).eq_empty_or_nonempty.symm
    · obtain ⟨S, hS, -⟩ := not_not.1 hp.2
      exact ⟨S, hS.1, hS.2⟩
    · exact ⟨∅, Set.empty_subset _, he ▸ hR, fun S hS => absurd (Set.empty_subset S) hS.2⟩

/-! ### Looking at the whole catalogue alone is not enough -/
/-- Sets that contain some pair `2k, 2k+1`, or are infinite. -/
def U : Set (Set ℕ) := {S | (∃ k, 2 * k ∈ S ∧ 2 * k + 1 ∈ S) ∨ S.Infinite}
abbrev pr : ℕ → Set ℕ → Prop := fun p m => p ∈ m

theorem excludes_U (S : Set ℕ) : Excludes Set.univ pr (· ∈ U) {False} S ↔ S ∈ U := by
  constructor
  · intro h
    by_contra hS
    exact h S ⟨trivial, fun _ hp => hp⟩ (by simpa using hS)
  · intro hS m hm hX
    have hsub : S ⊆ m := fun p hp => hm.2 p hp
    have : m ∈ U := hS.imp (fun ⟨k, h⟩ => ⟨k, hsub h.1, hsub h.2⟩) (·.mono hsub)
    simp [this] at hX

theorem pair_support (k : ℕ) : IsSupport Set.univ pr (· ∈ U) {False} Set.univ {2 * k, 2 * k + 1} := by
  refine ⟨Set.subset_univ _, (excludes_U _).2 (.inl ⟨k, by simp, by simp⟩), fun T hT hx => ?_⟩
  obtain ⟨j, h0, h1⟩ | h := (excludes_U _).1 hx
  · have a := hT.1 h0
    have b := hT.1 h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at a b
    obtain rfl : j = k := by omega
    exact hT.2 (Set.insert_subset h0 (Set.singleton_subset_iff.2 h1))
  · exact h ((Set.toFinite _).subset hT.1)

/-- Every premise is relevant, so withdrawing the irrelevant ones is harmless, and yet the catalogue is not complete. -/
theorem whole_not_enough : (∀ p, Relevant Set.univ pr (· ∈ U) {False} Set.univ p) ∧
    ¬ MinComplete (Excluding Set.univ pr (· ∈ U) {False}) Set.univ := by
  constructor
  · intro p
    refine ⟨_, pair_support (p / 2), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · intro hc
    have hinf : (Set.range fun k : ℕ => 2 * k).Infinite :=
      Set.infinite_range_of_injective fun a b h => Nat.eq_of_mul_eq_mul_left Nat.two_pos h
    obtain ⟨S, hS, hx, hmin⟩ := hc (Set.range fun k => 2 * k) (Set.subset_univ _) ((excludes_U _).2 (.inr hinf))
    obtain ⟨k, -, h⟩ | h := (excludes_U _).1 hx
    · obtain ⟨j, hj⟩ := hS h; simp only at hj; omega
    · obtain ⟨p, hp⟩ := h.nonempty
      exact hmin _ (Set.sdiff_singleton_ssubset.2 hp) ((excludes_U _).2 (.inr (h.sdiff (Set.finite_singleton p))))
#print axioms supports_iff
#print axioms minComplete_iff_irrelevant
#print axioms whole_not_enough
end D3.Q04
