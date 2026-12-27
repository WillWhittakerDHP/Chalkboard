import CascadeMemory.Settling.Obstructions.ChangingAccess
import CascadeMemory.Support.Transversals.MutualBlockers
set_option autoImplicit false
namespace P03
open Set _root_.Inquiry.Resolution Cascade.Support Cascade.Support.Transversals Cascade.Settling
open Cascade.Settling.Remedies Cascade.Settling.Obstructions Cascade.Family.UpperSets.Boundary
variable {X Y ι O Q : Type}

/-- Opponents: for each number of readings left, positions with no common response; the start is among those for `n`. -/
def opponents (Q : Type) (R : X → Y → Prop) (q : Q) (n : ℕ) (Γ : Set X) : Set (ℕ → Set (Q × Set X)) :=
  {F | (q, Γ) ∈ F n ∧ ∀ k, ∀ s ∈ F k, s.2 ∉ mentionSome R}

/-- The opponent can answer the test `i` wherever it is accessible, and keep to its positions. -/
def answers (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) (i : ι) (F : ℕ → Set (Q × Set X)) : Prop :=
  ∀ k, ∀ s ∈ F (k + 1), i ∈ acc s.1 → ∃ o, (next s.1 i o, cell t s.2 i o) ∈ F k

variable {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q} {n : ℕ} {Γ : Set X}

/-- Settling with the tests `S` only is an exclusion, with opponents as situations and tests as premises. -/
theorem excludes_iff_settleable (S : Set ι) :
    Excludes (opponents Q R q n Γ) (answers t acc next) (fun _ => ()) univ S ↔
      SettleableFrom R t (fun q => acc q ∩ S) next q n Γ := by
  constructor
  · intro h
    by_contra hn
    refine h (fun k => {s | ¬ SettleableFrom R t (fun q => acc q ∩ S) next s.1 k s.2})
      ⟨⟨hn, fun k s hs hm => ?_⟩, fun i hi k s hs hacc => ?_⟩ trivial
    · cases k with
      | zero => exact hs (settleableFrom_zero_iff.2 hm)
      | succ k => exact hs (settleableFrom_succ_iff.2 (.inl hm))
    · by_contra hc
      push Not at hc
      exact hs (settleableFrom_succ_iff.2 (.inr ⟨i, ⟨hacc, hi⟩, fun o => not_not.1 (hc o)⟩))
  · rintro h F ⟨⟨hF, hR⟩, hS⟩ -
    induction n generalizing q Γ with
    | zero => exact hR _ _ hF (settleableFrom_zero_iff.1 h)
    | succ n ih =>
      obtain h | ⟨i, hi, h⟩ := settleableFrom_succ_iff.1 h
      · exact hR _ _ hF h
      · obtain ⟨o, ho⟩ := hS i hi.2 n _ hF hi.1
        exact ih (h o) ho

/-- The tests that beat the opponent somewhere. -/
def beats (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) (F : ℕ → Set (Q × Set X)) : Set ι :=
  {i | ∃ k, ∃ s ∈ F (k + 1), i ∈ acc s.1 ∧ ∀ o, (next s.1 i o, cell t s.2 i o) ∉ F k}

theorem viol_eq (F : ℕ → Set (Q × Set X)) : viol (answers t acc next) univ F = beats t acc next F := by
  ext i; simp [viol, answers, beats]

/-- Withdrawing `D` prevents settling within `n` readings iff all tests that beat some one opponent are in `D`. -/
theorem not_settleable_diff_iff (D : Set ι) :
    ¬ SettleableFrom R t (fun q => acc q \ D) next q n Γ ↔ ∃ F ∈ opponents Q R q n Γ, beats t acc next F ⊆ D := by
  have e : (fun q => acc q \ D) = fun q => acc q ∩ (univ \ D) := by ext; simp
  rw [e, ← excludes_iff_settleable, not_excludes_diff_iff]
  simp [viol_eq]

/-- With finitely many tests, minimal sufficient sets of tests and minimal fatal withdrawals are each other's minimal
transversals; the latter are the minimal sets `beats F`. -/
theorem blockers [Finite ι] :
    minimals {D | ¬ SettleableFrom R t (fun q => acc q \ D) next q n Γ} =
        minimals (beats t acc next '' opponents Q R q n Γ) ∧
    {S | Minimal (fun S => SettleableFrom R t (fun q => acc q ∩ S) next q n Γ) S} =
        minimals (blocker (minimals (beats t acc next '' opponents Q R q n Γ))) := by
  have e : viol (answers t acc next) univ '' {m ∈ opponents Q R q n Γ | (fun _ => ()) m ∈ (univ : Set Unit)} =
      beats t acc next '' opponents Q R q n Γ := by simp [viol_eq]
  constructor
  · rw [← e, ← minimals_losses_eq]
    congr 1; ext D
    simp only [mem_ofPred_eq, excludes_iff_settleable]
    rw [show (fun q => acc q \ D) = fun q => acc q ∩ (univ \ D) by ext; simp]
  · rw [← e, ← (mutual_blockers (toFinite univ)).1]
    ext S
    simp only [mem_ofPred_eq, IsSupport, subset_univ, true_and, excludes_iff_settleable]
    rw [minimal_iff_forall_lt]

/-- With one reading left there is a single least fatal withdrawal. -/
theorem one_reading (h : Γ ∉ mentionSome R) (D : Set ι) :
    ¬ SettleableFrom R t (fun q => acc q \ D) next q 1 Γ ↔ {i ∈ acc q | ∀ o, cell t Γ i o ∈ mentionSome R} ⊆ D := by
  rw [show 1 = 0 + 1 from rfl, settleableFrom_succ_iff]
  simp only [settleableFrom_zero_iff, h, false_or, not_exists, not_and]
  exact ⟨fun k i hi => by_contra fun hD => k i ⟨hi.1, hD⟩ hi.2, fun k i hi hc => hi.2 (k ⟨hi.1, hc⟩)⟩

/-- Reading two bits to name both. -/
def bit (i : Bool) (x : Bool × Bool) : Bool := if i then x.1 else x.2

theorem two_readings_not_unique (D : Set Bool) :
    ¬ SettleableFrom (fun x y : Bool × Bool => x = y) bit (fun _ : Unit => univ \ D) (fun _ _ _ => ()) () 2 univ ↔
      D.Nonempty := by
  constructor
  · intro h
    by_contra hD
    rw [not_nonempty_iff_eq_empty] at hD
    subst hD
    refine h (settleableFrom_succ_iff.2 (.inr ⟨true, by simp, fun o => settleableFrom_succ_iff.2 (.inr ⟨false, by simp,
      fun o' => settleableFrom_zero_iff.2 ⟨(o, o'), ?_⟩⟩)⟩))
    rintro ⟨a, b⟩ hx
    simp [cell, bit] at hx ⊢
    exact hx
  · rintro ⟨d, hd⟩
    -- the opponent keeps the two cases that agree on the other bit
    rw [not_settleable_diff_iff]
    refine ⟨fun _ => {s | ∃ a b, a ∈ s.2 ∧ b ∈ s.2 ∧ a ≠ b ∧ bit (!d) a = bit (!d) b},
      ⟨⟨if d then (true, true) else (true, true), if d then (false, true) else (true, false), ?_⟩, ?_⟩, ?_⟩
    · cases d <;> simp [bit]
    · rintro k s ⟨a, b, ha, hb, hne, -⟩ ⟨y, hy⟩
      exact hne ((hy a ha).trans (hy b hb).symm)
    · rintro i ⟨k, s, ⟨a, b, ha, hb, hne, he⟩, -, ho⟩
      by_contra hi
      have hid : i = !d := by
        have : i ≠ d := fun e => hi (e ▸ hd)
        cases i <;> cases d <;> simp_all
      subst hid
      exact ho (bit (!d) a) ⟨a, b, ⟨ha, rfl⟩, ⟨hb, he.symm⟩, hne, he⟩
end P03
#print axioms P03.not_settleable_diff_iff
#print axioms P03.blockers
#print axioms P03.one_reading
#print axioms P03.two_readings_not_unique
