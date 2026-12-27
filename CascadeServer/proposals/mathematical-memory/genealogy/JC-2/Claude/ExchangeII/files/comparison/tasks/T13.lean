import Mathlib
import Form.Identity
import Form.LeafClaimWitness

set_option autoImplicit false

namespace Task

open _root_.Form _root_.Form.LeafClaim

def Sided (m : ℕ) : Bool → Claim → Prop
  | _, .tt | _, .ff | _, .within _ _ | _, .same _ _ => True
  | b, .reach (.var _) (.var _) ℓ => b = true ∨ ℓ ≤ m
  | b, .reach _ _ _ => b = true
  | b, .ex _ _ φ => b = true ∧ Sided m b φ
  | b, .all _ _ φ => b = false ∧ Sided m b φ
  | b, .not φ => Sided m (!b) φ
  | b, .and φ ψ | b, .or φ ψ => Sided m b φ ∧ Sided m b ψ

def Mixed (m : ℕ) : Claim → Prop
  | .tt | .ff | .within _ _ | .same _ _ | .reach _ _ _ => True
  | .ex _ _ φ => Sided m true φ
  | .all _ _ φ => Sided m false φ
  | .not φ => Mixed m φ
  | .and φ ψ | .or φ ψ => Mixed m φ ∧ Mixed m ψ

def weight : Claim → ℕ
  | .tt | .ff | .within _ _ | .same _ _ => 1
  | .reach _ _ ℓ => ℓ + 1
  | .ex _ _ φ | .all _ _ φ | .not φ => weight φ + 1
  | .and φ ψ | .or φ ψ => weight φ + weight ψ + 1

theorem goal {P : Pres} {G : Comp} (hG : P.Completes G) {φ : Claim} (hφ : Mixed 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ weight φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by sorry

end Task
