import CascadeMemory.State.Observation.Distinguishability
import CascadeMemory.Family.Expansion.ConsequentialRefinement
import CascadeMemory.Observation.FibreConstancy.RealizedDecoders

namespace Cascade.State.Observation.JointRecovery

open Cascade.Observation

variable {M S A B I : Type}

def Recovers (R : Set (M × S)) (f : M → A) : Prop :=
  Resolves R (f ∘ Prod.fst) Prod.snd

theorem joint_iff (R : Set (M × S)) (f : M → A) (g : M → B) :
    Recovers R (fun m => (f m, g m)) ↔
      ∀ p ∈ R, ∀ q ∈ R,
        f p.1 = f q.1 → g p.1 = g q.1 → p.2 = q.2 := by
  exact Cascade.Family.Expansion.Refinement.resolves_pair_iff_kernel
    (Γ := R) (s := f ∘ Prod.fst) (o := g ∘ Prod.fst)
    (q := Prod.snd)

theorem branch_iff (R : Set (M × S)) (f : M → A)
    (g : I → M → B) (k : A → I) :
    Recovers R (fun m => (f m, g (k (f m)) m)) ↔
      ∀ a, Recovers (withReading R f a) (g (k a)) := by
  rw [joint_iff]
  constructor
  · intro h a p hp q hq he
    change p ∈ R ∧ f p.1 = a at hp
    change q ∈ R ∧ f q.1 = a at hq
    change g (k a) p.1 = g (k a) q.1 at he
    apply h p hp.1 q hq.1 (hp.2.trans hq.2.symm)
    rw [hp.2, hq.2]
    exact he
  · intro h p hp q hq hf hg
    apply h (f p.1) p ⟨hp, rfl⟩ q ⟨hq, hf.symm⟩
    change g (k (f p.1)) p.1 = g (k (f p.1)) q.1
    rw [← hf] at hg
    exact hg

theorem adaptive_iff (R : Set (M × S)) (f : M → A)
    (g : I → M → B) :
    (∃ k : A → I,
      Recovers R (fun m => (f m, g (k (f m)) m))) ↔
    ∀ a, ∃ i, Recovers (withReading R f a) (g i) := by
  constructor
  · rintro ⟨k, hk⟩ a
    exact ⟨k a, (branch_iff R f g k).mp hk a⟩
  · intro h
    choose k hk using h
    exact ⟨k, (branch_iff R f g k).mpr hk⟩

theorem same_situation_obstruction
    {R : Set (M × S)} {m : M} {s t : S}
    (hs : (m, s) ∈ R) (ht : (m, t) ∈ R)
    (hne : s ≠ t) (f : M → A) :
    ¬ Recovers R f := by
  intro h
  exact hne (h (m, s) hs (m, t) ht rfl)

theorem warrant_iff
    {R : Set (M × S)} {f : M → A}
    (h : Recovers R f) (a : A) (s : S) :
    Cascade.Answer.Field.Determined
      (withReading R f a) Prod.snd s ↔
    ∃ p ∈ R, f p.1 = a ∧ p.2 = s := by
  constructor
  · rintro ⟨⟨p, hp⟩, hall⟩
    exact ⟨p, hp.1, hp.2, hall p hp⟩
  · rintro ⟨p, hp, ha, hs⟩
    refine ⟨⟨p, hp, ha⟩, ?_⟩
    intro q hq
    exact (h q hq.1 p hp (hq.2.trans ha.symm)).trans hs

namespace Four

abbrev Point := Bool × Bool

def state (p : Point) := Bool.xor p.1 p.2

def gate (i : Bool) (p : Point) :=
  if p.1 = i then p.2 else false

theorem adaptive :
    Resolves Set.univ
      (fun p : Point => (p.1, gate p.1 p)) state := by
  intro p _ q _ he
  have e : p = q := by
    simpa [gate] using he
  exact congrArg state e

theorem no_fixed_second (i : Bool) :
    ¬ Resolves Set.univ
      (fun p : Point => (p.1, gate i p)) state := by
  intro h
  cases i with
  | false =>
    have e := h (true, false) (Set.mem_univ _)
      (true, true) (Set.mem_univ _) rfl
    cases e
  | true =>
    have e := h (false, false) (Set.mem_univ _)
      (false, true) (Set.mem_univ _) rfl
    cases e

theorem gates_fail :
    ¬ Resolves Set.univ
      (fun p : Point => (gate false p, gate true p)) state := by
  intro h
  have e := h (false, false) (Set.mem_univ _)
    (true, false) (Set.mem_univ _) rfl
  cases e

theorem first_alone_fails :
    ¬ Resolves Set.univ (fun p : Point => p.1) state := by
  intro h
  have e := h (false, false) (Set.mem_univ _)
    (false, true) (Set.mem_univ _) rfl
  cases e

theorem selected_answer_alone_fails :
    ¬ Resolves Set.univ (fun p : Point => gate p.1 p) state := by
  intro h
  have e := h (false, false) (Set.mem_univ _)
    (true, false) (Set.mem_univ _) rfl
  cases e

end Four
end Cascade.State.Observation.JointRecovery
