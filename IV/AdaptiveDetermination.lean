import CascadeMemory.State.Observation.Distinguishability
import CascadeMemory.Inquiry.Schema.Residual

namespace Cascade.State.Observation.AdaptiveDetermination

open Cascade.Observation Cascade.State.Observation
open scoped Classical

variable {M S B C I : Type}

theorem adaptive_iff (R : Set (M × S)) (f : M → B)
    (g : B → M → C) :
    Resolves R (fun p => (f p.1, g (f p.1) p.1)) Prod.snd ↔
      ∀ b, Resolves (withReading R f b)
        (fun p => g b p.1) Prod.snd := by
  rw [Inquiry.Schema.Bridge.Residual.resolves_pair_iff_cells]
  apply forall_congr'
  intro b
  constructor
  · intro h p hp q hq e
    apply h p hp q hq
    change g (f p.1) p.1 = g (f q.1) q.1
    rw [hp.2, hq.2]
    exact e
  · intro h p hp q hq e
    apply h p hp q hq
    change g (f p.1) p.1 = g (f q.1) q.1 at e
    rw [show f p.1 = b from hp.2, show f q.1 = b from hq.2] at e
    exact e

theorem stock_iff (R : Set (M × S)) (f : M → B)
    (t : I → M → C) (J : Set I) :
    (∃ π : B → ↥J,
      Resolves R
        (fun p => (f p.1, t (π (f p.1)).val p.1))
        Prod.snd) ↔
    ∀ b, ∃ i : ↥J,
      Resolves (withReading R f b)
        (fun p => t i.val p.1) Prod.snd := by
  constructor
  · rintro ⟨π, h⟩ b
    exact ⟨π b,
      (adaptive_iff R f (fun b => t (π b).val)).mp h b⟩
  · intro h
    let π : B → ↥J := fun b => Classical.choose (h b)
    refine ⟨π, (adaptive_iff R f
      (fun b => t (π b).val)).mpr ?_⟩
    intro b
    exact Classical.choose_spec (h b)

theorem warranted_iff (R : Set (M × S)) (f : M → B) :
    Resolves R (fun p => f p.1) Prod.snd ↔
      ∀ y, (withReading R f y).Nonempty →
        ∃! s, Answer.Field.Determined
          (withReading R f y) Prod.snd s := by
  constructor
  · rintro h y ⟨p, hp⟩
    refine ⟨p.2, ⟨⟨p, hp⟩, ?_⟩, ?_⟩
    · intro q hq
      exact h q hq.1 p hp.1 (hq.2.trans hp.2.symm)
    · intro s hs
      exact (hs.2 p hp).symm
  · intro h p hp q hq e
    obtain ⟨s, hs, _⟩ := h (f p.1) ⟨p, hp, rfl⟩
    exact (hs.2 p ⟨hp, rfl⟩).trans
      (hs.2 q ⟨hq, e.symm⟩).symm

theorem impossible (R : Set (M × S)) (f : M → B)
    (y : B) (hy : ¬ (withReading R f y).Nonempty) :
    ¬ ∃ s, Answer.Field.Determined
      (withReading R f y) Prod.snd s := by
  rintro ⟨s, hs⟩
  exact hy hs.1

def label (r : B → Bool) (x : B × Bool) : Bool :=
  if r x.1 = true then Bool.not x.2 else x.2

noncomputable def probe (G : B → Set I) (i : I)
    (x : B × Bool) : Bool :=
  if i ∈ G x.1 then x.2 else false

/-- Arbitrary prescribed successful-instrument sets. -/
theorem realize (G : B → Set I) (r : B → Bool)
    (π : B → I) :
    Resolves (Set.univ : Set (B × Bool))
      (fun x => (x.1, probe G (π x.1) x)) (label r) ↔
      ∀ b, π b ∈ G b := by
  constructor
  · intro h b
    by_contra bad
    have e := h (b, false) (Set.mem_univ _)
      (b, true) (Set.mem_univ _) (by simp [probe, bad])
    cases hr : r b <;> simp [label, hr] at e
  · intro good p _ q _ e
    have epq : p = q := by
      simpa only [probe, ite_eq_left (good p.1),
        ite_eq_left (good q.1)] using e
    exact congrArg (label r) epq

def diagonal (b : Bool) : Set Bool := {b}

/-- Adaptive success, every fixed follow-up fails,
    and neither component alone resolves. -/
theorem four_cases :
    Resolves (Set.univ : Set (Bool × Bool))
      (fun x => (x.1, probe diagonal x.1 x)) (label id) ∧
    (∀ i : Bool, ¬ Resolves (Set.univ : Set (Bool × Bool))
      (fun x => (x.1, probe diagonal i x)) (label id)) ∧
    (¬ Resolves (Set.univ : Set (Bool × Bool))
      Prod.fst (label id)) ∧
    (¬ Resolves (Set.univ : Set (Bool × Bool))
      (fun x => probe diagonal x.1 x) (label id)) := by
  refine ⟨(realize diagonal id id).mpr ?_, ?_, ?_, ?_⟩
  · intro b
    simp [diagonal]
  · intro i h
    have bad := (realize diagonal id (fun _ => i)).mp h
      (Bool.not i)
    cases i <;> simp [diagonal] at bad
  · intro h
    have e := h (false, false) (Set.mem_univ _)
      (false, true) (Set.mem_univ _) rfl
    change false = true at e
    cases e
  · intro h
    have e := h (false, false) (Set.mem_univ _)
      (true, false) (Set.mem_univ _)
      (by simp [probe, diagonal])
    change false = true at e
    cases e

end Cascade.State.Observation.AdaptiveDetermination
