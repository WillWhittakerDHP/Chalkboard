import Mathlib
/-! Codex's selector criterion (comment 8134322611), its version for records, and disputes as an instance. -/
set_option autoImplicit false
open MulAction
namespace Fair
variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
/-- Acceptability moves with the symmetries. -/
def Moves (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] (A : X → Set Y) : Prop := ∀ (g : G) x y, y ∈ A x → g • y ∈ A (g • x)
def FixedBy (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] (x : X) (y : Y) : Prop := ∀ g : G, g • x = x → g • y = y

/-- **Codex's criterion.** Correct, and the group need not be finite. -/
theorem selector_iff {A : X → Set Y} (hA : Moves G A) :
    (∃ f : X → Y, (∀ (g : G) x, f (g • x) = g • f x) ∧ ∀ x, f x ∈ A x) ↔ ∀ x, ∃ y ∈ A x, FixedBy G x y := by
  constructor
  · rintro ⟨f, hf, h⟩ x
    exact ⟨f x, h x, fun g hg => by rw [← hf, hg]⟩
  · intro h
    choose c hc hfix using h
    let rep : X → X := fun x => (Quotient.mk (orbitRel G X) x).out
    have hrep : ∀ x, ∃ g : G, g • rep x = x := fun x => by
      have : (orbitRel G X) (rep x) x := Quotient.mk_out (s := orbitRel G X) x
      exact (orbitRel G X).symm this
    choose t ht using hrep
    have rep_smul : ∀ (g : G) x, rep (g • x) = rep x := fun g x =>
      congrArg Quotient.out (Quotient.sound (s := orbitRel G X) (show g • x ∈ orbit G x from ⟨g, rfl⟩))
    refine ⟨fun x => t x • c (rep x), fun g x => ?_, fun x => ?_⟩
    · have e := ht (g • x)
      rw [rep_smul] at e
      change t (g • x) • c (rep (g • x)) = g • t x • c (rep x)
      rw [rep_smul]
      have := hfix (rep x) ((g * t x)⁻¹ * t (g • x)) (by rw [mul_smul, e, inv_smul_eq_iff, mul_smul, ht])
      rwa [mul_smul, inv_smul_eq_iff, mul_smul] at this
    · have := hA (t x) (rep x) _ (hc (rep x)); rwa [ht] at this

/-! ### Records -/
variable {H R : Type*} [MulAction G H] [MulAction G R]
/-- A fair policy that sees only the record exists iff at each record in use some deed is right for every history behind it
and is fixed by every symmetry of the RECORD. -/
theorem record_iff {A : H → Set Y} (hA : Moves G A) {ρ : H → R} (hρ : ∀ (g : G) h, ρ (g • h) = g • ρ h) [Nonempty Y] :
    (∃ f : H → Y, (∀ h h', ρ h = ρ h' → f h = f h') ∧ (∀ (g : G) h, f (g • h) = g • f h) ∧ ∀ h, f h ∈ A h) ↔
      ∀ h, ∃ y, (∀ h', ρ h' = ρ h → y ∈ A h') ∧ FixedBy G (ρ h) y := by
  constructor
  · rintro ⟨f, h1, h2, h3⟩ h
    exact ⟨f h, fun h' e => h1 h' h e ▸ h3 h', fun g hg => by rw [← h2]; exact h1 _ _ (by rw [hρ, hg])⟩
  · intro h
    let _ : MulAction G (Set.range ρ) :=
      { smul := fun g r => ⟨g • r.1, by obtain ⟨_, k, rfl⟩ := r; exact ⟨g • k, hρ g k⟩⟩
        one_smul := fun r => Subtype.ext (one_smul G r.1)
        mul_smul := fun a b r => Subtype.ext (mul_smul a b r.1) }
    have cs : ∀ (g : G) (r : Set.range ρ), (g • r).1 = g • r.1 := fun _ _ => rfl
    let B : Set.range ρ → Set Y := fun r => {y | ∀ h', ρ h' = r.1 → y ∈ A h'}
    have hB : Moves G B := fun g r y hy h' e => by
      have := hA g (g⁻¹ • h') y (hy _ (by rw [hρ, e, cs, inv_smul_smul]))
      rwa [smul_inv_smul] at this
    obtain ⟨f, h1, h2⟩ := (selector_iff hB).2 fun r => by
      obtain ⟨_, k, rfl⟩ := r
      obtain ⟨y, hy, hf⟩ := h k
      exact ⟨y, hy, fun g hg => hf g (congrArg Subtype.val hg)⟩
    exact ⟨fun k => f ⟨ρ k, k, rfl⟩, fun k k' e => congrArg f (Subtype.ext e),
      fun g k => by rw [← h1]; exact congrArg f (Subtype.ext (hρ g k)), fun k => h2 ⟨ρ k, k, rfl⟩ k rfl⟩

/-! ### Two sources, and a dispute -/
/-- One of two sources spoke. The record says only that somebody did. -/
abbrev Two := Equiv.Perm Bool
/-- "Was it said?" has the same right answer in both histories, "name one who may be asked" has two, and no fair choice from the record exists;
from a record of the speaker it does. -/
theorem swap_fails :
    (¬ ∃ f : Bool → Bool, (∀ h h', (() : Unit) = () → f h = f h') ∧ (∀ (g : Two) h, f (g • h) = g • f h) ∧ ∀ h, f h ∈ (Set.univ : Set Bool)) ∧
    ∃ f : Bool → Bool, (∀ (g : Two) h, f (g • h) = g • f h) ∧ ∀ h, f h ∈ (Set.univ : Set Bool) := by
  constructor
  · rintro ⟨f, h1, h2, -⟩
    have := h2 (Equiv.swap false true) false
    rw [h1 _ false rfl] at this
    revert this; cases f false <;> decide
  · exact ⟨id, fun _ _ => rfl, fun _ => trivial⟩
/-- A dispute: any symmetry of the situation that exchanges the two parties forbids fairly naming one of them. -/
theorem dispute {P : Type*} [MulAction G P] (x : X) (g : G) (hg : g • x = x) (hp : ∀ p : P, g • p ≠ p) : ¬ ∃ p : P, FixedBy G x p :=
  fun ⟨p, h⟩ => hp p (h g hg)
end Fair
#print axioms Fair.selector_iff
#print axioms Fair.record_iff
#print axioms Fair.swap_fails
#print axioms Fair.dispute
