import CascadeMemory.Inquiry.Attribution.InterventionEquivalence
import CascadeMemory.Reference.Designation.AttributionPreservation
import CascadeMemory.Reference.Kinds.PresupposedClaims
import CascadeMemory.Withdrawal.Records.Signature
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import CascadeMemory.Withdrawal.SurvivalDepth
import CascadeMemory.Withdrawal.Reopening
import CascadeMemory.Organization.Occupancy.Attribution
import CascadeMemory.Histories.Records.WithdrawnGrounds

/-!
# Attribution: the verdict, the support, and the credit

A determination has a finite *support* `A`: the sources (bearers, grounds, causes) it now rests on.  Three accounts of it
are compared.  The *verdict* says only whether `A` is nonempty.  The *support* is `A`.  The *credit* names the members
of `A` that come first in an order of precedence.
-/

set_option autoImplicit false

namespace N4

open Cascade
open Cascade.Withdrawal.SurvivalDepth (SameAtDepth sameAtDepth_iff sameAtEveryDepth_iff)

/-! ## 1. Grain: which withdrawals a record of sources up to `f` answers -/

section Grain
variable {S G : Type*}

/-- A record that keeps each support only up to `f` answers the withdrawal `T`, for all finite supports, iff `T` does
not divide a class of `f`. -/
theorem grain_answers_iff [DecidableEq G] (f : S → G) (T : Set S) :
    (∀ A B : Finset S, A.image f = B.image f → ((A : Set S) ⊆ T ↔ (B : Set S) ⊆ T)) ↔
      ∀ s t, f s = f t → (s ∈ T ↔ t ∈ T) := by
  constructor
  · intro h s t e
    simpa using h {s} {t} (by simp [e])
  · intro h
    have key : ∀ A B : Finset S, A.image f = B.image f → (A : Set S) ⊆ T → (B : Set S) ⊆ T := by
      intro A B e hA b hb
      have : f b ∈ A.image f := e ▸ Finset.mem_image_of_mem f hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 this
      exact (h a b hab).1 (hA ha)
    exact fun A B e => ⟨key A B e, key B A e.symm⟩

/-- The least grain for a repertoire `𝒯` of withdrawals: `f` answers every one iff it refines "in the same members of
`𝒯`". -/
theorem least_grain [DecidableEq G] (f : S → G) (𝒯 : Set (Set S)) :
    (∀ T ∈ 𝒯, ∀ A B : Finset S, A.image f = B.image f → ((A : Set S) ⊆ T ↔ (B : Set S) ⊆ T)) ↔
      ∀ s t, f s = f t → ∀ T ∈ 𝒯, (s ∈ T ↔ t ∈ T) := by
  simp only [grain_answers_iff]
  exact ⟨fun h s t e T hT => h T hT s t e, fun h T hT s t e => h s t e T hT⟩

/-- The verdict is the grain with one class: it answers only the withdrawal of nothing and of everything. -/
theorem verdict_grain (T : Set S) :
    (∀ A B : Finset S, (A.Nonempty ↔ B.Nonempty) → ((A : Set S) ⊆ T ↔ (B : Set S) ⊆ T)) ↔ T = ∅ ∨ T = Set.univ := by
  have e : ∀ A B : Finset S, A.image (fun _ => ()) = B.image (fun _ => ()) ↔ (A.Nonempty ↔ B.Nonempty) := by
    intro A B
    rcases A.eq_empty_or_nonempty with rfl | hA <;> rcases B.eq_empty_or_nonempty with rfl | hB <;>
      simp_all [Finset.image_const, eq_comm]
  simp only [← e, grain_answers_iff, true_implies]
  constructor
  · intro h
    rcases T.eq_empty_or_nonempty with h0 | ⟨s, hs⟩
    · exact .inl h0
    · exact .inr (Set.eq_univ_of_forall fun t => (h s t).1 hs)
  · rintro (rfl | rfl) <;> simp

end Grain

/-! ## 2. When the verdict suffices on a given class of supports -/

section Suffices
variable {S : Type*}

/-- One withdrawal `T`.  On the class `𝒰` the verdict now determines the verdict after `T` iff `T` removes every
nonempty support of the class or none. -/
theorem verdict_suffices_one (𝒰 : Set (Finset S)) (T : Set S) :
    (∃ F : Prop → Prop, ∀ A ∈ 𝒰, (F A.Nonempty ↔ ¬ (A : Set S) ⊆ T)) ↔
      (∀ A ∈ 𝒰, A.Nonempty → (A : Set S) ⊆ T) ∨ (∀ A ∈ 𝒰, A.Nonempty → ¬ (A : Set S) ⊆ T) := by
  constructor
  · rintro ⟨F, hF⟩
    by_cases h : F True
    · right; intro A hA hn; exact (hF A hA).1 (by simpa [hn] using h)
    · left; intro A hA hn; by_contra hc; exact h (by simpa [hn] using (hF A hA).2 hc)
  · rintro (h | h)
    · refine ⟨fun _ => False, fun A hA => ?_⟩
      rcases A.eq_empty_or_nonempty with rfl | hn
      · simp
      · simp [h A hA hn]
    · refine ⟨id, fun A hA => ?_⟩
      rcases A.eq_empty_or_nonempty with rfl | hn
      · simp
      · simp [h A hA hn, hn]

/-- All withdrawals of at most `k` sources.  On `𝒰` the verdict suffices iff every nonempty support has more than `k`
members, or there is only one nonempty support. -/
theorem verdict_suffices_depth (𝒰 : Set (Finset S)) (k : ℕ) :
    (∀ A ∈ 𝒰, ∀ B ∈ 𝒰, (A.Nonempty ↔ B.Nonempty) → SameAtDepth k A B) ↔
      (∀ A ∈ 𝒰, A.Nonempty → k < A.card) ∨ (∀ A ∈ 𝒰, ∀ B ∈ 𝒰, A.Nonempty → B.Nonempty → A = B) := by
  simp only [sameAtDepth_iff]
  constructor
  · intro h
    by_cases hc : ∀ A ∈ 𝒰, A.Nonempty → k < A.card
    · exact .inl hc
    · push Not at hc
      obtain ⟨C, hC, hn, hk⟩ := hc
      have one : ∀ A ∈ 𝒰, A.Nonempty → A = C := fun A hA hA' =>
        (h A hA C hC (by simp [hA', hn])).resolve_right fun h' => absurd h'.2 (by omega)
      exact .inr fun A hA B hB hA' hB' => (one A hA hA').trans (one B hB hB').symm
  · intro h A hA B hB e
    rcases A.eq_empty_or_nonempty with rfl | hA'
    · left; by_contra hne
      exact absurd (e.2 (Finset.nonempty_iff_ne_empty.2 (Ne.symm hne))) (by simp)
    · rcases h with h | h
      · exact .inr ⟨h A hA hA', h B hB (e.1 hA')⟩
      · exact .inl (h A hA B hB hA' (e.1 hA'))

end Suffices

/-! ## 3. Credit: what the support does not say -/

section Credit
variable {S : Type*}

/-- `s` is credited in the support `A` under the precedence `r` (`r s t`: `s` is met no later than `t`). -/
def Credited (r : S → S → Prop) (A : Finset S) (s : S) : Prop := s ∈ A ∧ ∀ t ∈ A, r s t

/-- On a class closed under taking pairs, two precedences give the same credits iff they agree on every pair the class
contains.  So the credit is the support together with the order of the sources that can be present together. -/
theorem credit_iff_pairs [DecidableEq S] (𝒰 : Set (Finset S)) (h𝒰 : ∀ A ∈ 𝒰, ∀ s ∈ A, ∀ t ∈ A, {s, t} ∈ 𝒰)
    {r r' : S → S → Prop} (hr : ∀ s, r s s) (hr' : ∀ s, r' s s) :
    (∀ A ∈ 𝒰, ∀ s, Credited r A s ↔ Credited r' A s) ↔ ∀ s t, {s, t} ∈ 𝒰 → (r s t ↔ r' s t) := by
  constructor
  · intro h s t hst
    simpa [Credited, hr, hr'] using h _ hst s
  · intro h A hA s
    exact and_congr_right fun hs => forall₂_congr fun t ht => h s t (h𝒰 A hA s hs t ht)

/-- All linear precedences credit alike at `A` iff `A` has at most one member. -/
theorem credit_forced_iff (A : Finset S) :
    (∀ r r' : S → S → Prop, IsLinearOrder S r → IsLinearOrder S r' → ∀ s, Credited r A s ↔ Credited r' A s) ↔
      A.card ≤ 1 := by
  classical
  constructor
  · intro h
    by_contra hc
    let l : LinearOrder S := linearOrderOfSTO (WellOrderingRel (α := S))
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have h1 : IsLinearOrder S (fun a b => l.le a b) :=
      { refl := l.le_refl, trans := l.le_trans, antisymm := l.le_antisymm, total := l.le_total }
    have h2 : IsLinearOrder S (fun a b => l.le b a) :=
      { refl := l.le_refl, trans := fun a b c x y => l.le_trans _ _ _ y x,
        antisymm := fun a b x y => l.le_antisymm _ _ y x, total := fun a b => l.le_total b a }
    obtain ⟨m, c1⟩ : ∃ m, Credited (fun a b => l.le a b) A m :=
      letI := l; ⟨A.min' hne, A.min'_mem hne, fun t ht => A.min'_le t ht⟩
    have c2 := (h _ _ h1 h2 m).1 c1
    exact hc (Finset.card_le_one.2 fun a ha b hb =>
      (l.le_antisymm _ _ (c1.2 a ha) (c2.2 a ha)).symm.trans (l.le_antisymm _ _ (c1.2 b hb) (c2.2 b hb)))
  · intro h r r' hr hr' s
    refine and_congr_right fun hs => forall₂_congr fun t ht => ?_
    obtain rfl := Finset.card_le_one.1 h s hs t ht
    exact iff_of_true (hr.refl s) (hr'.refl s)

/-- Withdrawing the credited source removes the determination iff it stood alone. -/
theorem but_for_iff {r : S → S → Prop} {A : Finset S} {s : S} (h : Credited r A s) :
    (A : Set S) ⊆ {s} ↔ A.card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · intro hs; exact ⟨s, by ext t; simpa using ⟨fun ht => hs ht, fun e => e ▸ h.1⟩⟩
  · rintro ⟨t, rfl⟩
    have := h.1
    simp_all

/-- The two sufficiencies exclude each other.  If a class has two different nonempty supports and the verdict answers
every withdrawal of one source, then at each nonempty support the credit depends on the precedence. -/
theorem no_coarse_account_for_both (𝒰 : Set (Finset S)) {A B : Finset S} (hA : A ∈ 𝒰) (hB : B ∈ 𝒰) (hAn : A.Nonempty)
    (hBn : B.Nonempty) (hAB : A ≠ B)
    (h : ∀ A ∈ 𝒰, ∀ B ∈ 𝒰, (A.Nonempty ↔ B.Nonempty) → SameAtDepth 1 A B) :
    ∀ C ∈ 𝒰, C.Nonempty → ¬ ∀ r r' : S → S → Prop, IsLinearOrder S r → IsLinearOrder S r' →
      ∀ s, Credited r C s ↔ Credited r' C s := by
  intro C hC hn hc
  have := (credit_forced_iff C).1 hc
  rcases (verdict_suffices_depth 𝒰 1).1 h with h | h
  · exact absurd (h C hC hn) (by omega)
  · exact hAB (h A hA B hB hAn hBn)

end Credit

/-! ## 4. The two barriers -/

namespace Barriers
open Cascade.Inquiry.Attribution.InterventionEquivalence

/-- The support of "the cart stops": the closed barriers. -/
def closed (s : Settings) : Finset (Fin 2) := Finset.univ.filter fun i => s i = true

/-- Precedence in route order. -/
def prec : Order → Fin 2 → Fin 2 → Prop
  | .firstThenSecond, i, j => i ≤ j
  | .secondThenFirst, i, j => j ≤ i

instance (o : Order) (i j : Fin 2) : Decidable (prec o i j) := by cases o <;> unfold prec <;> infer_instance

theorem stops_iff (o : Order) (s : Settings) : stops o s = true ↔ (closed s).Nonempty := by
  cases o <;> revert s <;> decide

theorem arrester_iff (o : Order) (s : Settings) (i : Fin 2) :
    arrester o s = some i ↔ Credited (prec o) (closed s) i := by
  unfold Credited; cases o <;> revert s i <;> decide

theorem prec_linear (o : Order) : IsLinearOrder (Fin 2) (prec o) := by
  cases o
  · exact { refl := fun a => le_refl a, trans := fun _ _ _ => le_trans, antisymm := fun _ _ => le_antisymm,
            total := fun a b => le_total a b }
  · exact { refl := fun a => le_refl a, trans := fun _ _ _ h h' => le_trans h' h,
            antisymm := fun _ _ h h' => le_antisymm h' h, total := fun a b => le_total b a }

/-- Which admitted settings let the stop profile name the arrester: exactly those without both barriers closed. -/
theorem profile_names_arrester_iff (𝒮 : Set Settings) :
    (∃ crit : (Settings → Bool) → Settings → Option (Fin 2), ∀ o, ∀ s ∈ 𝒮, crit (stops o) s = arrester o s) ↔
      ∀ s ∈ 𝒮, (closed s).card ≤ 1 := by
  constructor
  · rintro ⟨crit, h⟩ s hs
    have e : arrester .firstThenSecond s = arrester .secondThenFirst s := by
      rw [← h _ s hs, ← h _ s hs, stops_eq]
    revert e; clear hs; revert s; decide
  · intro h
    refine ⟨fun _ s => arrester .firstThenSecond s, fun o s hs => ?_⟩
    cases o
    · rfl
    · refine Option.ext fun i => ?_
      rw [arrester_iff, arrester_iff]
      exact (credit_forced_iff _).2 (h s hs) _ _ (prec_linear _) (prec_linear _) i

/-- The starting theorem, from the criterion. -/
theorem no_profile_attribution' (crit : (Settings → Bool) → Settings → Option (Fin 2)) :
    ¬ ∀ o s, crit (stops o) s = arrester o s := fun h =>
  absurd ((profile_names_arrester_iff Set.univ).1 ⟨crit, fun o s _ => h o s⟩ bothClosed trivial) (by decide)

/-- One reading that is no stop reading restores the order: the arrester with both barriers closed. -/
theorem one_reading_restores : Function.Injective fun o => arrester o bothClosed := by
  intro o o'; cases o <;> cases o' <;> decide

/-- With at most one barrier closed, "it stops" names the arrester (with the setting) but does not say whether it still
stops when barrier `0` is released.  With both always closed it is the other way round. -/
theorem release_contrast :
    (¬ ∃ F : Prop → Prop, ∀ A ∈ ({∅, {0}, {1}} : Set (Finset (Fin 2))), (F A.Nonempty ↔ ¬ (A : Set (Fin 2)) ⊆ {0})) ∧
      ∃ F : Prop → Prop, ∀ A ∈ ({∅, {0, 1}} : Set (Finset (Fin 2))), (F A.Nonempty ↔ ¬ (A : Set (Fin 2)) ⊆ {0}) := by
  rw [verdict_suffices_one, verdict_suffices_one]
  constructor
  · rintro (h | h)
    · simpa using h {1} (by simp) (by simp)
    · exact h {0} (by simp) (by simp) (by simp)
  · right
    rintro A (rfl | rfl) hn
    · simp at hn
    · intro h; simpa using h (show (1 : Fin 2) ∈ _ by simp)

end Barriers

/-! ## 5. Existing theorems as instances -/

namespace Instances

/-- `Signature.sig_any_eq_iff`: reports `true` are the support, one withdrawal, depth `1`. -/
theorem sig_any (n : ℕ) (x y : Fin n → Bool) :
    Withdrawal.Signature.sig Withdrawal.Signature.anyT x = Withdrawal.Signature.sig Withdrawal.Signature.anyT y ↔
      x = y ∨ (Withdrawal.Signature.TwoTrue x ∧ Withdrawal.Signature.TwoTrue y) := by
  let A (z : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => z i = true
  have two : ∀ z, 1 < (A z).card ↔ Withdrawal.Signature.TwoTrue z := fun z => by
    rw [Finset.one_lt_card]; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Withdrawal.Signature.TwoTrue]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, h, ha, hb⟩, fun ⟨a, b, h, ha, hb⟩ => ⟨a, ha, b, hb, h⟩⟩
  have inj : A x = A y ↔ x = y := by
    refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
    have := Finset.ext_iff.1 h i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this
  rw [← two, ← two, ← inj, ← sameAtDepth_iff]
  simp only [Withdrawal.Signature.sig, Prod.mk.injEq, funext_iff, Withdrawal.Signature.anyT_full,
    Withdrawal.Signature.anyT_remove, decide_eq_decide]
  constructor
  · rintro ⟨h0, h1⟩ D hD
    rw [← not_iff_not]
    rcases D.eq_empty_or_nonempty with rfl | hn
    · simpa [A, Finset.filter_eq_empty_iff, Finset.subset_empty] using h0
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hD (Finset.card_pos.2 hn))
      simpa [A, Finset.subset_iff, and_comm] using h1 j
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have := h ∅ (by simp); rw [← not_iff_not] at this
      simpa [A, Finset.filter_eq_empty_iff, Finset.subset_empty] using this
    · have := h {j} (by simp); rw [← not_iff_not] at this
      simpa [A, Finset.subset_iff, and_comm] using this

/-- `EntryLedger.fut_withdraw_question_iff`: the accepting documents are the support, withdrawals of any depth. -/
theorem ledger_question {P D : Type*} [DecidableEq P] [DecidableEq D] (S S' : Withdrawal.Ledgers.EntryLedger.State P D)
    (p : P) :
    Withdrawal.Ledgers.EntryLedger.Fut Withdrawal.Ledgers.EntryLedger.act
        (fun T => p ∈ Withdrawal.Ledgers.EntryLedger.inForce T) Withdrawal.Ledgers.EntryLedger.withdrawals S S' ↔
      ∀ d, (Withdrawal.Ledgers.EntryLedger.status S p d = .accepted ↔
        Withdrawal.Ledgers.EntryLedger.status S' p d = .accepted) := by
  open Withdrawal.Ledgers.EntryLedger in
  let A (T : State P D) : Finset D := ((T.filter fun e => e.accepted ∧ e.content = p).map Entry.doc).toFinset
  have mem : ∀ T d, d ∈ A T ↔ (⟨p, d, true⟩ : Entry P D) ∈ T := by
    intro T d
    simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨⟨_, _, _⟩, ⟨h, h1, h2⟩, h3⟩ => by simp only at h1 h2 h3; subst h1 h2 h3; exact h,
      fun h => ⟨_, ⟨h, rfl, rfl⟩, rfl⟩⟩
  have after : ∀ T (L : List D), p ∈ inForce (runOps act T (L.map Op.withdraw)) ↔ ¬ A T ⊆ L.toFinset := by
    intro T L
    simp only [mem_inForce_iff, mem_runOps_withdraws, Finset.not_subset, mem, List.mem_toFinset]
  have words : Fut act (fun T => p ∈ inForce T) withdrawals S S' ↔ ∀ k, SameAtDepth k (A S) (A S') := by
    constructor
    · intro h k W _
      have := Iff.of_eq (h (W.toList.map Op.withdraw) (by
        intro o ho; obtain ⟨d, -, rfl⟩ := List.mem_map.1 ho; exact ⟨d, rfl⟩))
      simpa [after, not_iff_not] using this
    · intro h w hw
      obtain ⟨L, rfl⟩ : ∃ L : List D, L.map Op.withdraw = w := by
        induction w with
        | nil => exact ⟨[], rfl⟩
        | cons o w ih =>
          obtain ⟨d, rfl⟩ := hw o (by simp)
          obtain ⟨L, rfl⟩ := ih fun o ho => hw o (by simp [ho])
          exact ⟨d :: L, rfl⟩
      exact propext (by dsimp only; rw [after, after, not_iff_not]; exact h _ L.toFinset le_rfl)
  rw [words, sameAtEveryDepth_iff, Finset.ext_iff]
  simp only [mem, status_eq_accepted_iff]

/-- Two supports, one that the withdrawal `{a}` removes and one that it does not: the verdict does not suffice. -/
theorem not_suffices {S : Type*} {a : S} {A B : Finset S} (hA : A.Nonempty) (hA' : (A : Set S) ⊆ {a})
    (hB : ¬ (B : Set S) ⊆ {a}) : ¬ ∃ F : Prop → Prop, ∀ C ∈ ({A, B} : Set (Finset S)), (F C.Nonempty ↔ ¬ (C : Set S) ⊆ {a}) := by
  rw [verdict_suffices_one]
  have hBn : B.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hB (by simp [h])
  rintro (h | h)
  · exact hB (h B (by simp) hBn)
  · exact h A (by simp) hA hA'

open Reference.Designation in
/-- `no_withdraw_on_contents`, from the criterion at the supports `{0}` and `{1}`. -/
theorem no_withdraw_contents : ¬ ∃ F : Set (Case → Prop) → Set Case, ∀ xs, F (contents xs) =
    famC (fixedDesig 1) ExClaim.holds (withdraw 0 xs) := by
  rintro ⟨F, hF⟩
  obtain ⟨-, -, h, -, h1, h2⟩ := equal_counts_withdraw_differently
  refine not_suffices (a := 0) (A := {0}) (B := {1}) (by simp) (by simp) (by simp)
    ⟨fun _ => true ∉ Answer.Field (F (contents [obsAbsent 0])) (fun c => c.ex 1), ?_⟩
  rintro C (rfl | rfl)
  · rw [hF, h1]; simp
  · rw [h, hF, h2]; simp

open Reference.Kinds.SourcedOrganization in
/-- `no_withdraw_on_expansion`, from the criterion at the supports `{a}` and `{a, b}`. -/
theorem no_withdraw_expansion {M S X : Type} {Γ : Set M} (hΓ : Γ.Nonempty) (μ : X) {a b : S} (hab : b ≠ a) :
    ¬ ∃ W : Set (M × X) → Set (M × X), ∀ L ∈ [[(a, μ)], [(a, μ), (b, μ)]],
      W (Family.expand Γ fun _ => {ν | ∃ s, (s, ν) ∈ L}) = Family.expand Γ fun _ => {ν | ∃ s ≠ a, (s, ν) ∈ L} := by
  classical
  rintro ⟨W, h⟩
  obtain ⟨m, hm⟩ := hΓ
  have e : (fun _ : M => {ν : X | ∃ s, (s, ν) ∈ [(a, μ), (b, μ)]}) = fun _ => {ν | ∃ s, (s, ν) ∈ [(a, μ)]} := by
    simp [exists_or]
  refine not_suffices (a := a) (A := {a}) (B := {a, b}) (by simp) (by simp)
    (by intro h; exact hab (by simpa using h (show b ∈ _ by simp)))
    ⟨fun _ => (m, μ) ∈ W (Family.expand Γ fun _ => {ν | ∃ s, (s, ν) ∈ [(a, μ)]}), ?_⟩
  rintro C (rfl | rfl)
  · rw [h _ (by simp)]; simp [Family.expand]
  · rw [← e, h _ (by simp)]
    refine iff_of_true ⟨hm, b, hab, by simp⟩ fun h' => hab (by simpa using h' (show b ∈ _ by simp))

end Instances

/-! ## 6. Composite links: correcting the middle -/

namespace Composite

/-- Reports go to handles and `d` takes a handle to its bearer.  After the bearer of `h₀` alone is corrected to `c`, the
new bearer of a report is a function of the old one iff nothing changed or no other handle had that bearer. -/
theorem correction_iff {H C : Type*} [DecidableEq H] (d : H → C) (h₀ : H) (c : C) :
    (∃ F : C → C, ∀ h, Function.update d h₀ c h = F (d h)) ↔ c = d h₀ ∨ ∀ h ≠ h₀, d h ≠ d h₀ := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    refine or_iff_not_imp_right.2 fun h => ?_
    push Not at h
    obtain ⟨h, hne, e⟩ := h
    have h1 := hF h₀; have h2 := hF h
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hne, e] at h2
    exact h1.trans h2.symm
  · rintro (rfl | h)
    · exact ⟨id, fun h => by simp⟩
    · refine ⟨fun x => if x = d h₀ then c else x, fun k => ?_⟩
      by_cases hk : k = h₀
      · subst hk; simp
      · simp [hk, h k hk]

/-- The condition of `Histories.Records.image_update_eq_iff`: the set of grounds in force can be corrected as a set iff
each ground determines its corrected ground. -/
theorem grounds_correctable_iff {Hist ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι → Set Hist) (r : ι) (φ : Set Hist) :
    (open scoped Classical in
      Finset.univ.image (Function.update i r φ) = insert φ ((Finset.univ.image i).erase (i r))) ↔
      ∃ F : Set Hist → Set Hist, ∀ s, Function.update i r φ s = F (i s) := by
  rw [correction_iff]
  convert Histories.Records.image_update_eq_iff i r φ

open Organization.Occupancy.Attribution in
/-- A corrected replacement date.  For reports dated in `A`, the old bearer determines the corrected one iff no report
falls between the dates or none falls after both. -/
theorem occupancy_correction_iff {T K : Type*} [LinearOrder T] {a b : K} (hab : a ≠ b) {d d' : T} (hd : d ≤ d')
    (A : Set T) :
    (∃ F : K → K, ∀ t ∈ A, repl a b d' t = F (repl a b d t)) ↔
      (∀ t ∈ A, t ∉ Set.Ico d d') ∨ ∀ t ∈ A, t < d' := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    by_contra h
    push Not at h
    obtain ⟨⟨t, ht, h1, h2⟩, u, hu, h3⟩ := h
    have e1 := hF t ht; have e2 := hF u hu
    simp only [repl, h2, not_lt.2 h1, not_lt.2 h3, not_lt.2 (hd.trans h3), ite_true, ite_false] at e1 e2
    exact hab (e1.trans e2.symm)
  · rintro (h | h)
    · refine ⟨id, fun t ht => ?_⟩
      by_cases h1 : t < d
      · simp [repl, h1, h1.trans_le hd]
      · have h2 : ¬ t < d' := fun h2 => h t ht ⟨not_lt.1 h1, h2⟩
        simp [repl, h1, h2]
    · exact ⟨fun _ => a, fun t ht => by simp [repl, h t ht]⟩

end Composite

/-! ## 7. Erasing the source -/

namespace Erasure
open Reference.Designation

/-- Every claim is ascribed to source `0`. -/
def anon (xs : List ExClaim) : List ExClaim := xs.map fun x => { x with src := 0 }

/-- What is admitted, hence every answer now, does not notice. -/
theorem admitted_anon (base : Set Case) (xs : List ExClaim) :
    famC base ExClaim.holds (anon xs) = famC base ExClaim.holds xs := by
  ext c; simp [famC, anon, ExClaim.holds]

/-- What a withdrawal leaves does. -/
theorem withdraw_anon :
    famC (fixedDesig 1) ExClaim.holds (withdraw 0 (anon [obsAbsent 1])) ≠
      famC (fixedDesig 1) ExClaim.holds (withdraw 0 [obsAbsent 1]) := by
  intro h
  obtain ⟨-, -, -, -, h1, h2⟩ := equal_counts_withdraw_differently
  have : withdraw 0 (anon [obsAbsent 1]) = withdraw 0 [obsAbsent 0] := rfl
  rw [this] at h
  rw [h, h2] at h1
  simpa using h1.ge (Set.mem_univ true)

end Erasure
end N4

#print axioms N4.grain_answers_iff
#print axioms N4.least_grain
#print axioms N4.verdict_grain
#print axioms N4.verdict_suffices_one
#print axioms N4.verdict_suffices_depth
#print axioms N4.credit_iff_pairs
#print axioms N4.credit_forced_iff
#print axioms N4.but_for_iff
#print axioms N4.no_coarse_account_for_both
#print axioms N4.Barriers.arrester_iff
#print axioms N4.Barriers.profile_names_arrester_iff
#print axioms N4.Barriers.no_profile_attribution'
#print axioms N4.Barriers.release_contrast
#print axioms N4.Instances.sig_any
#print axioms N4.Instances.ledger_question
#print axioms N4.Instances.no_withdraw_contents
#print axioms N4.Instances.no_withdraw_expansion
#print axioms N4.Composite.correction_iff
#print axioms N4.Composite.grounds_correctable_iff
#print axioms N4.Composite.occupancy_correction_iff
#print axioms N4.Erasure.admitted_anon
#print axioms N4.Erasure.withdraw_anon
#print axioms N4.Barriers.one_reading_restores
#print axioms N4.Instances.not_suffices
