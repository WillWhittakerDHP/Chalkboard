import Shared
import CascadeMemory.Settling.Remedies.RecurringTests
import CascadeMemory.Settling.Strategies.Residue
import CascadeMemory.Choice.Transversal.Allowance

/-!
# Settling, from two equations

Definitions are the present ones.  Everything is proved from `from_zero` and `from_succ`, for access that may change;
fixed access is the case of one access state (`fixed_iff`).
-/

set_option autoImplicit false
namespace B4
open Cascade.Settling Cascade.Settling.Remedies Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Choice.Transversal (Breaks)
open Cascade.Choice.Transversal.Allowance (splitOnRoute)

variable {X Y Y' ι O Q : Type} {R : X → Y → Prop} {R' : X → Y' → Prop} {t : ι → X → O} {acc : Q → Set ι}
  {next : Q → ι → O → Q} {q : Q} {n m : ℕ} {Γ Δ : Set X} {A A' : Set ι}

theorem from_zero : SettleableFrom R t acc next q 0 Γ ↔ Γ ∈ mentionSome R := by
  constructor
  · rintro ⟨_ | _, hw, hs⟩
    exacts [⟨_, hs⟩, hw.elim]
  · exact fun ⟨y, hy⟩ => ⟨.done y, trivial, hy⟩

theorem from_succ : SettleableFrom R t acc next q (n + 1) Γ ↔
    Γ ∈ mentionSome R ∨ ∃ i ∈ acc q, ∀ o, SettleableFrom R t acc next (next q i o) n (cell t Γ i o) := by
  constructor
  · rintro ⟨_ | ⟨i, k⟩, hw, hs⟩
    exacts [.inl ⟨_, hs⟩, .inr ⟨i, hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩]
  · rintro (⟨y, hy⟩ | ⟨i, hi, h⟩)
    · exact ⟨.done y, trivial, hy⟩
    · choose k hk using h
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem from_of_mem (h : Γ ∈ mentionSome R) : SettleableFrom R t acc next q n Γ := by
  cases n
  exacts [from_zero.2 h, from_succ.2 (.inl h)]

theorem fixed_iff : Settleable R t A n Γ ↔ SettleableFrom R t (fun _ : Unit => A) (fun _ _ _ => ()) () n Γ := by
  have key (σ : Tree ι O Y) : ∀ n, σ.Within A n ↔ σ.WithinFrom (fun _ : Unit => A) (fun _ _ _ => ()) () n := by
    induction σ with
    | done => exact fun n => by cases n <;> exact Iff.rfl
    | ask i k ih => exact fun n => by cases n with
      | zero => exact Iff.rfl
      | succ n => exact and_congr_right fun _ => forall_congr' fun o => ih o n
  exact exists_congr fun σ => and_congr_left' (key σ n)

theorem fixed_zero : Settleable R t A 0 Γ ↔ Γ ∈ mentionSome R := fixed_iff.trans from_zero

theorem fixed_succ : Settleable R t A (n + 1) Γ ↔
    Γ ∈ mentionSome R ∨ ∃ i ∈ A, ∀ o, Settleable R t A n (cell t Γ i o) := by
  simp only [fixed_iff, from_succ]

/-- **One monotonicity**: in the demand (which may have other responses), the access, the allowance and the family. -/
theorem from_mono (hR : mentionSome R ⊆ mentionSome R') {acc' : Q → Set ι} (ha : ∀ q, acc q ⊆ acc' q) (hn : n ≤ m)
    (hΓ : Δ ⊆ Γ) (h : SettleableFrom R t acc next q n Γ) : SettleableFrom R' t acc' next q m Δ := by
  have down {Γ Δ : Set X} (hΓ : Δ ⊆ Γ) (h : Γ ∈ mentionSome R) : Δ ∈ mentionSome R' :=
    hR (h.imp fun _ h x hx => h x (hΓ hx))
  induction n generalizing q m Γ Δ with
  | zero => exact from_of_mem (down hΓ (from_zero.1 h))
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact from_succ.2 ((from_succ.1 h).imp (down hΓ) fun ⟨i, hi, h⟩ =>
      ⟨i, ha q hi, fun o => ih (by omega) (show cell t Δ i o ⊆ cell t Γ i o from fun _ hx => ⟨hΓ hx.1, hx.2⟩) (h o)⟩)

theorem fixed_mono (hR : mentionSome R ⊆ mentionSome R') (hA : A ⊆ A') (hn : n ≤ m) (hΓ : Δ ⊆ Γ)
    (h : Settleable R t A n Γ) : Settleable R' t A' m Δ :=
  fixed_iff.2 (from_mono hR (fun _ => hA) hn hΓ (fixed_iff.1 h))

/-- **One lower bound.** Unresolved families `C k`, one in reach of every reading as long as the allowance lasts, defeat
the allowance; so does any larger family. -/
theorem not_from_of_trap {C : ℕ → Set (Q × Set X)} (h0 : ∀ k, ∀ s ∈ C k, s.2 ∉ mentionSome R)
    (h1 : ∀ k, ∀ s ∈ C (k + 1), ∀ i ∈ acc s.1, ∃ o, ∃ Δ ⊆ cell t s.2 i o, (next s.1 i o, Δ) ∈ C k)
    (h : (q, Δ) ∈ C n) (hΔ : Δ ⊆ Γ) : ¬ SettleableFrom R t acc next q n Γ := fun hs => by
  replace hs := from_mono (Set.Subset.refl _) (fun _ => Set.Subset.refl _) le_rfl hΔ hs
  clear hΔ
  induction n generalizing q Δ with
  | zero => exact h0 _ _ h (from_zero.1 hs)
  | succ n ih =>
    obtain hm | ⟨i, hi, hs⟩ := from_succ.1 hs
    · exact h0 _ _ h hm
    · obtain ⟨o, Δ', hΔ', hC⟩ := h1 n _ h i hi
      exact ih hC (from_mono (Set.Subset.refl _) (fun _ => Set.Subset.refl _) le_rfl hΔ' (hs o))

theorem not_fixed_of_inseparable (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty) (hs : Inseparable t A Δ) (hR : Δ ∉ mentionSome R)
    (n : ℕ) : ¬ Settleable R t A n Γ := by
  rw [fixed_iff]
  refine not_from_of_trap (C := fun _ => {s | s.2 = Δ}) (Δ := Δ) (fun _ s (h : s.2 = Δ) => h ▸ hR)
    (fun _ s (h : s.2 = Δ) i hi => ?_) rfl hΔ
  exact ⟨t i hne.some, Δ, fun x hx => ⟨h ▸ hx, hs i hi x hx _ hne.some_mem⟩, rfl⟩

/-- Reading every test once settles whatever these tests can settle. -/
theorem fixed_card_of_inseparable [Nonempty Y] (B : Finset ι)
    (h : ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t ↑B Δ → Δ ∈ mentionSome R) : Settleable R t ↑B B.card Γ := by
  classical
  induction B using Finset.induction_on generalizing Γ with
  | empty =>
    refine fixed_zero.2 (Γ.eq_empty_or_nonempty.elim (fun he => ⟨Classical.arbitrary Y, by simp [he]⟩) fun hne => ?_)
    exact h Γ subset_rfl hne fun i hi => by simp at hi
  | insert i B hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    refine fixed_succ.2 (.inr ⟨i, by simp, fun o => fixed_mono subset_rfl (by simp) le_rfl subset_rfl
      (ih fun Δ hΔ hne hs => h Δ (fun x hx => (hΔ hx).1) hne fun j hj x hx y hy => ?_)⟩)
    obtain rfl | hj := Finset.mem_insert.1 hj
    exacts [(hΔ hx).2.trans (hΔ hy).2.symm, hs j hj x hx y hy]

theorem from_of_forall_cell {i : ι} (hi : i ∈ acc q) (hfin : (Set.range (t i)).Finite)
    (h : ∀ o, ∃ n, SettleableFrom R t acc next (next q i o) n (cell t Γ i o)) :
    ∃ n, SettleableFrom R t acc next q n Γ := by
  choose n hn using h
  obtain ⟨m, hm⟩ := (hfin.image n).bddAbove
  refine ⟨m + 1, from_succ.2 (.inr ⟨i, hi, fun o => ?_⟩)⟩
  by_cases ho : o ∈ Set.range (t i)
  · exact from_mono subset_rfl (fun _ => subset_rfl) (hm ⟨o, ho, rfl⟩) subset_rfl (hn o)
  · have hY : ∀ σ : Tree ι O Y, Nonempty Y := fun σ => by
      induction σ with
      | done y => exact ⟨y⟩
      | ask i k ih => exact ih o
    obtain ⟨σ, -⟩ := hn o
    exact from_of_mem ⟨(hY σ).some, fun x hx => (ho ⟨x, hx.2⟩).elim⟩

/-- **Waiting for a test.** `δ q i` bounds how long `i` has to be waited for in state `q`: at `0` it is accessible, and
above `0` some accessible reading, whatever its outcome, lowers it.  If the tests of `U` always wait at most `W`, then
`n` readings from `U` become `n * (W + 1)` readings.  No timetable: what is read, and with which outcome, may decide
what is accessible next. -/
theorem from_of_wait {U : Set ι} {W : ℕ} (δ : Q → ι → ℕ) (h0 : ∀ q, ∀ i ∈ U, δ q i = 0 → i ∈ acc q)
    (h1 : ∀ q, ∀ i ∈ U, ∀ k, δ q i = k + 1 → ∃ j ∈ acc q, ∀ o, δ (next q j o) i ≤ k) (hW : ∀ q, ∀ i ∈ U, δ q i ≤ W)
    (h : Settleable R t U n Γ) : SettleableFrom R t acc next q (n * (W + 1)) Γ := by
  induction n generalizing q Γ with
  | zero => exact from_of_mem (fixed_zero.1 h)
  | succ n ih =>
    obtain h | ⟨i, hi, h⟩ := fixed_succ.1 h
    · exact from_of_mem h
    have wait : ∀ w q Δ, Δ ⊆ Γ → δ q i ≤ w → SettleableFrom R t acc next q (n * (W + 1) + 1 + w) Δ := by
      intro w
      induction w with
      | zero =>
        exact fun q Δ hΔ hq => from_succ.2 (.inr ⟨i, h0 q i hi (by omega), fun o =>
          ih (fixed_mono subset_rfl subset_rfl le_rfl (show cell t Δ i o ⊆ cell t Γ i o from fun x hx => ⟨hΔ hx.1, hx.2⟩) (h o))⟩)
      | succ w iw =>
        intro q Δ hΔ hq
        obtain hq' | hq' := Nat.lt_or_ge w (δ q i)
        · obtain ⟨j, hj, hd⟩ := h1 q i hi w (by omega)
          exact from_succ.2 (.inr ⟨j, hj, fun o => iw _ _ (fun x hx => hΔ hx.1) (hd o)⟩)
        · exact from_mono subset_rfl (fun _ => subset_rfl) (by omega) subset_rfl (iw q Δ hΔ hq')
    exact from_mono subset_rfl (fun _ => subset_rfl) (by rw [Nat.succ_mul]; omega) subset_rfl
      (wait W q Γ subset_rfl (hW q i hi))

/-- Which question trees can be answered, by induction on the tree. -/
theorem exists_tree_iff [Nonempty Y] : Settleable R t A n Γ ↔ ∃ τ : Tree ι O Unit, τ.Within A n ∧
    ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t τ S := by
  constructor
  · intro h
    induction n generalizing Γ with
    | zero => exact ⟨.done (), trivial, fun S hS _ hn => (hn ((fixed_zero.1 h).imp fun _ h x hx => h x (hS hx))).elim⟩
    | succ n ih =>
      obtain h | ⟨i, hi, h⟩ := fixed_succ.1 h
      · exact ⟨.done (), trivial, fun S hS _ hn => (hn (h.imp fun _ h x hx => h x (hS hx))).elim⟩
      choose τ hw hτ using fun o => ih (h o)
      refine ⟨.ask i τ, ⟨hi, hw⟩, fun S hS hne hn => or_iff_not_imp_left.2 fun _ o ho => ?_⟩
      exact hτ o S (fun x hx => ⟨hS hx, ho x hx⟩) hne hn
  · rintro ⟨τ, hw, h⟩
    induction τ generalizing n Γ with
    | done =>
      refine fixed_iff.2 (from_of_mem (Γ.eq_empty_or_nonempty.elim (fun he => ⟨Classical.arbitrary Y, by simp [he]⟩)
        fun hne => by_contra fun hn => h Γ subset_rfl hne hn))
    | ask i k ih =>
      obtain _ | n := n
      · exact hw.elim
      refine fixed_succ.2 (.inr ⟨i, hw.1, fun o => ih o (hw.2 o) fun S hS hne hn => ?_⟩)
      obtain ⟨x, hx, y, hy, hxy⟩ | hr := h S (fun x hx => (hS hx).1) hne hn
      exacts [(hxy ((hS hx).2.trans (hS hy).2.symm)).elim, hr o fun x hx => (hS hx).2]

theorem mem_orAmong {k : ℕ∞} : Γ ∈ mentionSome (orAmong R k) ↔ Γ ∈ mentionSome R ∨ Γ.encard ≤ k := by
  constructor
  · rintro ⟨y | C, h⟩
    · exact .inl ⟨y, h⟩
    · obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
      · simp
      · exact .inr ((Set.encard_le_encard fun x hx => (h x hx).1).trans (h x hx).2)
  · rintro (⟨y, h⟩ | h)
    exacts [⟨.inl y, h⟩, ⟨.inr Γ, fun x hx => ⟨hx, h⟩⟩]

end B4
#print axioms B4.from_of_wait
#print axioms B4.exists_tree_iff
#print axioms B4.fixed_card_of_inseparable
#print axioms B4.from_of_forall_cell
