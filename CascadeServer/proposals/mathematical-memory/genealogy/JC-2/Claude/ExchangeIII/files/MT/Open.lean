import Durable
import Device
import Withdrawals
import LocalSafety
import CascadeMemory.State.Observation.ForgettingWords
import ShortLists
/-! Six paused problems. Each is a proposition; none is claimed true. -/
set_option autoImplicit false
namespace Paused

/-- P1. Two worlds share an answer for ever iff they do for all words up to a length read off the number of worlds alone. -/
def P1 : Prop := ∀ (X Y E : Type) [Fintype X] (A : X → Y → Prop) (d : E → X → X), Trial.Durable.Total A → ∀ x y,
  (∀ w : List E, w.length ≤ (Fintype.card X) ^ 2 / 2 → ∃ a, A (Trial.walk d w x) a ∧ A (Trial.walk d w y) a) → Trial.Durable.Edge A d x y

/-- P2. If any two beginnings can be forgotten, all can, by a word of half the known length. -/
def P2 : Prop := ∀ (S A : Type) [Finite S] (act : A → S → S),
  (∀ s s', ∃ w : List A, Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s = Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s') →
  ∃ w : List A, 2 * w.length ≤ Nat.card S ^ 3 ∧ ∀ s s', Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s = Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act w s'

/-- P3. Policies for every bounded number of withdrawals give one policy for all of them. -/
def P3 : Prop := ∀ (G H S Y : Type) [Group G] [MulAction G H] [MulAction G S] [MulAction G Y] (A : H → List S → Set Y),
  G1.MovesT G A → ∀ E : Setoid H, G1.Inv G E → (∀ n, G1.Linked G A E n) →
  ∃ f : H → List S → Y, (∀ h h', E h h' → f h = f h') ∧ (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧
    (∀ h l, f h l ∈ A h l) ∧ G1.Keeps A f

/-- P4. A question stays answerable after every play iff it does for every two candidates; and then one fixed word,
chosen without looking, answers it for all candidates. -/
def P4 : Prop := ∀ (S A O I Q : Type) (D : RC.Device S A O) (q : I → Q) (C : Finset I) (f : I → S),
  (∀ P ⊆ C, P.card ≤ 2 → ∀ u, ∀ x ∈ P, RC.Forces D (RC.Settles q) (RC.cell D P f u x) (fun y => RC.run D u (f y))) →
  (∀ u, ∀ x ∈ C, RC.Forces D (RC.Settles q) (RC.cell D C f u x) (fun y => RC.run D u (f y))) ∧
  ∃ w : List A, ∀ x ∈ C, ∀ y ∈ C, RC.tr D w (f x) = RC.tr D w (f y) → q x = q y

/-- P5. Two acts, one situation at a time: is the growth in `N` slower than `2 ^ N`? -/
def P5 : Prop := ∃ C θ : ℝ, 0 < C ∧ 1 ≤ θ ∧ θ < 2 ∧ ∀ (X O : Type) (read : Bool → X → O) (eff : Bool → X → X)
  (I : Set (Set X)) (N : ℕ) (Γ : Finset X), Acts.Down I → Acts.Lasts (Acts.exact read eff) I → ∅ ∈ I → Acts.Local 1 I →
  (∀ x ∈ Γ, ∀ h, Acts.WinIn (Acts.exact read eff) Set.univ I N (Acts.state (Acts.exact read eff) h {x})) →
  ∃ w : List Bool, (w.length : ℝ) ≤ C * θ ^ N * Real.log (Γ.card + 1) + C * N ∧ Acts.Settles (Acts.exact read eff) I w (Γ : Set X)

/-- P6. For permutations, `n.choose 2` operations are sometimes needed, at every size. -/
def P6 : Prop := ∀ n, 2 ≤ n → ∃ (E : Type) (read : E → Fin n → Bool) (eff : E → Fin n → Fin n),
  (∀ e, Function.Injective (eff e)) ∧
  Acts.Win (Acts.exact read eff) (Successor.ForGood eff (Acts.answers (Acts.reply Eq))) Set.univ ∧
  ∀ w, Successor.ListSettles read eff Set.univ (Successor.ForGood eff (Acts.answers (Acts.reply Eq))) w → n.choose 2 ≤ w.length
end Paused
