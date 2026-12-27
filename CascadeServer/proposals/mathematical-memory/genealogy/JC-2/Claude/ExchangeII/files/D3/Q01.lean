import CascadeMemory.Support.Transversals.ViolationFamily
set_option autoImplicit false
namespace D3.Q01
open Cascade.Support Cascade.Support.Transversals
variable {M A P K : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A} {C : Set P}

/-- Every `K`-colouring of the catalogue has an excluding colour class iff any `K`-indexed family of unwanted
situations violates a common premise. -/
theorem every_colouring_iff [Nonempty K] :
    (∀ c : P → K, ∃ k, Excludes base prem q X {p ∈ C | c p = k}) ↔
      ∀ m : K → M, (∀ k, m k ∈ base ∧ q (m k) ∈ X) → ∃ p ∈ C, ∀ k, ¬ prem p (m k) := by
  have key (c : P → K) (k : K) : ¬ Excludes base prem q X {p ∈ C | c p = k} ↔
      ∃ m ∈ base, q m ∈ X ∧ viol prem C m ⊆ {p | c p ≠ k} := by
    rw [← not_excludes_diff_iff]
    have : {p ∈ C | c p = k} = C \ {p | c p ≠ k} := by ext p; simp
    rw [this]
  constructor
  · intro h m hm
    by_contra! hn
    classical
    let c : P → K := fun p => if hp : p ∈ C then (hn p hp).choose else Classical.arbitrary K
    obtain ⟨k, hk⟩ := h c
    refine (key c k).2 ⟨m k, (hm k).1, (hm k).2, fun p hp e => hp.2 ?_⟩ hk
    have h1 := (hn p hp.1).choose_spec
    have h2 : (hn p hp.1).choose = k := by simpa [c, hp.1] using e
    rwa [h2] at h1
  · intro h c
    by_contra! hn
    choose m hb hX hv using fun k => (key c k).1 (hn k)
    obtain ⟨p, hp, hall⟩ := h m fun k => ⟨hb k, hX k⟩
    exact hv (c p) ⟨hp, hall _⟩ rfl

/-- Two parts: whichever premises are withdrawn, they or the rest exclude, iff any two unwanted situations violate
a common premise. -/
theorem every_split_iff : (∀ D ⊆ C, Excludes base prem q X D ∨ Excludes base prem q X (C \ D)) ↔
    ∀ m ∈ base, q m ∈ X → ∀ m' ∈ base, q m' ∈ X → (viol prem C m ∩ viol prem C m').Nonempty := by
  constructor
  · intro h m hm hX m' hm' hX'
    by_contra hn
    rcases h (viol prem C m) (fun p hp => hp.1) with h | h
    · refine h m' ⟨hm', fun p hp => by_contra fun hq => hn ⟨p, hp, hp.1, hq⟩⟩ hX'
    · exact (not_excludes_diff_iff base prem q X).2 ⟨m, hm, hX, subset_rfl⟩ h
  · intro h D hD
    by_contra! hn
    obtain ⟨m, hm, hX, hs⟩ := (not_excludes_diff_iff base prem q X).1 hn.2
    rw [← Set.sdiff_sdiff_cancel_left hD] at hn
    obtain ⟨m', hm', hX', hs'⟩ := (not_excludes_diff_iff base prem q X).1 hn.1
    obtain ⟨p, hp, hp'⟩ := h m hm hX m' hm' hX'
    exact (hs' hp').2 (hs hp)

/-- With as many colours as unwanted situations, one premise alone excludes. -/
theorem single_of_every_colouring (h : ∀ c : P → {m // m ∈ base ∧ q m ∈ X},
    ∃ k, Excludes base prem q X {p ∈ C | c p = k}) (hne : ∃ m ∈ base, q m ∈ X) :
    ∃ p ∈ C, Excludes base prem q X {p} := by
  obtain ⟨m, hm⟩ := hne
  have : Nonempty {m // m ∈ base ∧ q m ∈ X} := ⟨⟨m, hm⟩⟩
  obtain ⟨p, hp, hall⟩ := every_colouring_iff.1 h (fun k => k.1) fun k => k.2
  exact ⟨p, hp, fun m hm hX => hall ⟨m, hm.1, hX⟩ (hm.2 p rfl)⟩
#print axioms every_colouring_iff
#print axioms every_split_iff
#print axioms single_of_every_colouring
end D3.Q01
