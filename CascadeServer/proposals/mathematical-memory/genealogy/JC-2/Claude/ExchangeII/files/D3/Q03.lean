import CascadeMemory.Settling.Obstructions.ChangingAccess
set_option autoImplicit false
namespace D3.Q03
open Set Cascade.Settling Cascade.Settling.Remedies Cascade.Settling.Obstructions _root_.Inquiry.Resolution
variable {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q}

theorem of_mentionSome {q : Q} {Γ : Set X} (h : Γ ∈ mentionSome R) (n : ℕ) : SettleableFrom R t acc next q n Γ := by
  cases n with
  | zero => exact settleableFrom_zero_iff.2 h
  | succ n => exact settleableFrom_succ_iff.2 (.inl h)

theorem succ {q : Q} {Γ : Set X} {n : ℕ} (h : SettleableFrom R t acc next q n Γ) :
    SettleableFrom R t acc next q (n + 1) Γ := by
  induction n generalizing q Γ with
  | zero => exact of_mentionSome (settleableFrom_zero_iff.1 h) _
  | succ n ih =>
    obtain h | ⟨i, hi, h⟩ := settleableFrom_succ_iff.1 h
    · exact of_mentionSome h _
    · exact settleableFrom_succ_iff.2 (.inr ⟨i, hi, fun o => ih (h o)⟩)

theorem mono {q : Q} {Γ : Set X} {m n : ℕ} (hmn : m ≤ n) (h : SettleableFrom R t acc next q m Γ) :
    SettleableFrom R t acc next q n Γ := Nat.le_induction h (fun _ _ => succ) n hmn

theorem singleton {q : Q} {x : X} {n : ℕ} (h : SettleableFrom R t acc next q n {x}) : {x} ∈ mentionSome R := by
  induction n generalizing q with
  | zero => exact settleableFrom_zero_iff.1 h
  | succ n ih =>
    obtain h | ⟨i, -, h⟩ := settleableFrom_succ_iff.1 h
    · exact h
    · have e : cell t {x} i (t i x) = {x} := by ext z; simp +contextual [cell]
      exact ih (e ▸ h (t i x))

/-- What can be settled at all from a state of access is settled within `|Q| (|Γ| - 1)` readings. -/
theorem settleableFrom_bound [Finite Q] [Nonempty Y] {Γ : Set X} (hΓ : Γ.Finite) {q : Q} {n : ℕ}
    (h : SettleableFrom R t acc next q n Γ) :
    SettleableFrom R t acc next q (Nat.card Q * (Γ.ncard - 1)) Γ := by
  induction hk : Γ.ncard using Nat.strong_induction_on generalizing Γ q n with
  | _ k ih =>
  obtain hk0 | hk1 | hk2 : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  · have : Γ = ∅ := (Set.ncard_eq_zero hΓ).1 (hk.trans hk0)
    exact of_mentionSome ⟨Classical.arbitrary Y, by simp [this]⟩ _
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.1 (hk.trans hk1)
    exact of_mentionSome (singleton h) _
  set B := Nat.card Q * (k - 2) with hB
  let W : ℕ → Set Q := fun j => {q | SettleableFrom R t acc next q (B + j) Γ}
  have hW (j : ℕ) : W j ⊆ W (j + 1) := fun _ h => succ h
  -- once a level adds no state, no further state is ever added
  have stable (j : ℕ) (hj : W (j + 1) ⊆ W j) {q : Q} {n : ℕ} (h : SettleableFrom R t acc next q n Γ) : q ∈ W j := by
    induction n generalizing q with
    | zero => exact of_mentionSome (settleableFrom_zero_iff.1 h) _
    | succ n ihn =>
      obtain h | ⟨i, hi, h⟩ := settleableFrom_succ_iff.1 h
      · exact of_mentionSome h _
      · refine hj (settleableFrom_succ_iff.2 (.inr ⟨i, hi, fun o => ?_⟩))
        have hsub : cell t Γ i o ⊆ Γ := fun _ hx => hx.1
        by_cases e : cell t Γ i o = Γ
        · have := h o
          rw [e] at this ⊢
          exact ihn this
        · have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne e) hΓ
          refine mono ?_ (ih _ (hk ▸ hlt) (hΓ.subset hsub) (h o) rfl)
          exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right B j)
  have grow (j : ℕ) : q ∈ W j ∨ j ≤ (W j).ncard := by
    induction j with
    | zero => exact .inr (Nat.zero_le _)
    | succ j ihj =>
      by_cases hj : W (j + 1) ⊆ W j
      · exact .inl (hW j (stable j hj h))
      · have := Set.ncard_lt_ncard (show W j ⊂ W (j + 1) from ⟨hW j, hj⟩) (Set.toFinite _)
        exact ihj.imp (hW j ·) (by omega)
  have hq : q ∈ W (Nat.card Q) := by
    obtain h | h := grow (Nat.card Q)
    · exact h
    · have : W (Nat.card Q) = univ := Set.eq_of_subset_of_ncard_le (subset_univ _) (by rwa [Set.ncard_univ])
      exact this ▸ mem_univ q
  have e : B + Nat.card Q = Nat.card Q * (k - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk2
    simp only [hB, Nat.add_sub_cancel_left, show 2 + k - 1 = k + 1 by omega, Nat.mul_succ]
  exact e ▸ hq

/-! ### The bound is attained for every number of states and of cases -/
section Sharp
variable [DecidableEq X] {r : ℕ}
/-- `none` tells nothing; `some i` asks "is it `i`?". -/
def test : Option X → X → Bool | none, _ => false | some i, x => decide (x = i)
/-- The point tests are open in the last state only; the empty test in the others. -/
def access (r : ℕ) (j : Fin (r + 1)) : Set (Option X) := {i | i = none ↔ j.val < r}
/-- The empty test leads to the next state, a point test back to the first. -/
def step (r : ℕ) (j : Fin (r + 1)) (i : Option X) (_ : Bool) : Fin (r + 1) := if i = none then j + 1 else 0

theorem sharp {Γ : Set X} (hf : Γ.Finite) (hne : Γ.Nonempty) (j : Fin (r + 1)) (n : ℕ) :
    SettleableFrom (fun x y : X => x = y) test (access r) (step r) j n Γ ↔ (r + 1) * (Γ.ncard - 1) ≤ n + j := by
  have hms {Δ : Set X} (hΔ : Δ.Finite) : Δ ∈ mentionSome (fun x y : X => x = y) ↔ Δ.ncard ≤ 1 := by
    have : Nonempty X := ⟨hne.some⟩
    rw [Set.ncard_le_one_iff_subset_singleton (hs := hΔ)]
    exact exists_congr fun a => Iff.rfl
  induction n generalizing Γ j with
  | zero =>
    rw [settleableFrom_zero_iff, hms hf]
    have := j.2
    constructor
    · intro h; simp [Nat.sub_eq_zero_of_le h]
    · intro h; by_contra hc
      have : (r + 1) * 1 ≤ (r + 1) * (Γ.ncard - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  | succ n ih =>
    rw [settleableFrom_succ_iff, hms hf]
    have hpos := (Set.ncard_pos hf).2 hne
    by_cases h1 : Γ.ncard ≤ 1
    · simp [h1, Nat.sub_eq_zero_of_le h1]
    simp only [h1, false_or]
    have hj := j.2
    have hno : cell test Γ none false = Γ := by ext x; simp [cell, test]
    have hsome (i : X) : cell test Γ (some i) false = Γ \ {i} := by ext x; simp [cell, test]
    have hmul : (r + 1) * (Γ.ncard - 1) = (r + 1) * (Γ.ncard - 2) + (r + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    by_cases hjr : j.val < r
    · have hv : (j + 1).val = j.val + 1 := Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hjr)
      have key : SettleableFrom (fun x y : X => x = y) test (access r) (step r) (j + 1) n Γ ↔
          (r + 1) * (Γ.ncard - 1) ≤ n + 1 + j :=
        (ih hf hne (j + 1)).trans (by rw [hv]; omega)
      rw [← key]
      constructor
      · rintro ⟨i, hi, h⟩
        obtain rfl : i = none := hi.2 hjr
        simpa [step, hno] using h false
      · refine fun h => ⟨none, by simp [access, hjr], fun o => ?_⟩
        cases o
        · simpa [step, hno] using h
        · exact of_mentionSome ⟨hne.some, fun x (hx : x ∈ Γ ∧ test none x = true) => absurd hx.2 (by simp [test])⟩ _
    · have hlast : j.val = r := by omega
      constructor
      · rintro ⟨i, hi, h⟩
        obtain _ | i := i
        · exact absurd (hi.1 rfl) hjr
        have h := h false
        have hc : Γ.ncard - 1 ≤ (Γ \ {i}).ncard := Set.pred_ncard_le_ncard_sdiff_singleton Γ i
        simp only [step, hsome, reduceCtorEq, ite_false] at h
        have := (ih (hf.subset sdiff_subset) (Set.nonempty_of_ncard_ne_zero (by omega)) 0).1 h
        have h3 : (r + 1) * (Γ.ncard - 2) ≤ (r + 1) * ((Γ \ {i}).ncard - 1) := Nat.mul_le_mul_left _ (by omega)
        simp only [Fin.val_zero] at this
        omega
      · intro h
        obtain ⟨i, hi⟩ := hne
        refine ⟨some i, by simp [access, hjr], fun o => ?_⟩
        have hc : (Γ \ {i}).ncard = Γ.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hi
        cases o
        · simp only [step, hsome, reduceCtorEq, ite_false]
          refine (ih (hf.subset sdiff_subset) (Set.nonempty_of_ncard_ne_zero (by omega)) 0).2 ?_
          rw [hc, show Γ.ncard - 1 - 1 = Γ.ncard - 2 by omega]
          simp only [Fin.val_zero]; omega
        · exact of_mentionSome ⟨i, fun x hx => by simpa [test] using hx.2⟩ _
end Sharp
#print axioms settleableFrom_bound
#print axioms sharp
end D3.Q03
