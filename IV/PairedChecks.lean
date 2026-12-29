import JointRecovery
import AdaptiveDetermination

namespace Cascade.State.Observation.PairedChecks
open Cascade.Observation

variable {M S B C I : Type}

def Criterion (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) : Prop :=
  Resolves R (fun p => (f p.1, t (k (f p.1)) p.1)) Prod.snd ↔
    ∀ b, Resolves (withReading R f b) (fun p => t (k b) p.1) Prod.snd

theorem viaKernel (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) :
    Criterion R f t k := JointRecovery.branch_iff R f t k

theorem viaCells (R : Set (M × S)) (f : M → B) (t : I → M → C) (k : B → I) :
    Criterion R f t k := AdaptiveDetermination.adaptive_iff R f (fun b => t (k b))

theorem two_ambiguous_readings [Nonempty I] (R : Set (M × S)) (f : M → B)
    (t : I → M → C) (k : B → I)
    (good : Resolves R (fun p => (f p.1, t (k (f p.1)) p.1)) Prod.snd)
    (bad : ∀ i, ¬ Resolves R (fun p => (f p.1, t i p.1)) Prod.snd) :
    ∃ p ∈ R, ∃ q ∈ R, ∃ r ∈ R, ∃ s ∈ R,
      f p.1 = f q.1 ∧ f r.1 = f s.1 ∧ f p.1 ≠ f r.1 ∧
      p.1 ≠ q.1 ∧ r.1 ≠ s.1 ∧ p.2 ≠ q.2 ∧ r.2 ≠ s.2 := by
  have collision (i : I) : ∃ p ∈ R, ∃ q ∈ R, f p.1 = f q.1 ∧ t i p.1 = t i q.1 ∧ p.2 ≠ q.2 := by
    by_contra! h
    apply bad i
    intro p hp q hq e
    exact h p hp q hq (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have distinct (p q : M × S) (hp : p ∈ R) (hq : q ∈ R) (ne : p.2 ≠ q.2) : p.1 ≠ q.1 := by
    intro same
    apply ne
    apply good p hp q hq
    exact congrArg (fun x => (f x, t (k (f x)) x)) same
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨p,hp,q,hq,epq,_,npq⟩ := collision i
  obtain ⟨r,hr,s,hs,ers,eq,nrs⟩ := collision (k (f p.1))
  refine ⟨p,hp,q,hq,r,hr,s,hs,epq,ers,?_,distinct p q hp hq npq,distinct r s hr hs nrs,npq,nrs⟩
  intro same
  apply nrs
  apply good r hr s hs
  exact Prod.ext ers (by change t (k (f r.1)) r.1 = t (k (f s.1)) s.1; rw [← ers, ← same]; exact eq)

end Cascade.State.Observation.PairedChecks
