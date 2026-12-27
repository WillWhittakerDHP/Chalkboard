import Reduction
import CascadeMemory.Inquiry.Revision.Justification
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Settling.Strategies.Settleability

/-!
# Reduction and the inquiry modules
Definitions, and the unfolding lemmas `ask_iff`, `preset_cons_iff`, are taken from the corpus; none of the theorems
recovered here is used.
-/

set_option autoImplicit false

namespace C2

/-! ## 1. Justifications (`Inquiry.Revision.Justification`) -/

section Justification
open Cascade.Inquiry.Revision.Justification
variable {M Tok : Type}

theorem derives_iff_cov (just : Tok → Set (Set Tok)) (E : Set Tok) (t : Tok) :
    Derives just E t ↔ Cov (fun t A => A ∈ just t) E t := by
  constructor <;> intro h <;> induction h with
  | _ => first | exact .done ‹_› | exact .asserted ‹_› | exact .step _ ‹_› ‹_› | exact .derived ‹_› ‹_›

/-- Recovers `Justification.isGreatest_not_derives`. -/
theorem isGreatest_not_derives' (just : Tok → Set (Set Tok)) (E : Set Tok) :
    IsGreatest {D : Set Tok | Disjoint D E ∧ ∀ t ∈ D, ∀ A ∈ just t, (A ∩ D).Nonempty} {t | ¬ Derives just E t} := by
  simp only [derives_iff_cov]
  exact isGreatest_trap _ E

/-- `Justification.in_diff_iff_minimal_environment` for every environment, when justifications have finitely many
antecedents; that theorem asks instead for a finite environment. -/
theorem in_diff_iff_minimal (J : JInquiry M Tok) (hJ : ∀ t, ∀ A ∈ J.just t, A.Finite) (E W : Set Tok) (t : Tok) :
    In J (E \ W) t ↔ ∃ L ⊆ E, Minimal (fun L => In J L t) L ∧ Disjoint L W := by
  simp only [In, derives_iff_cov]
  exact cov_diff_iff_minimal (fun s U hU => ⟨U, subset_rfl, hJ s U hU, hU⟩) W

/-- Alternative support is failure of conjunction: every node has one least environment, in the sense that any two
environments that derive it have a common part that does, iff no justification does any work. -/
theorem environments_meet_iff (just : Tok → Set (Set Tok)) :
    (∀ E E' t, Derives just E t → Derives just E' t → Derives just (E ∩ E') t) ↔
      ∀ t, ∀ A ∈ just t, t ∈ A ∨ Derives just ∅ t := by
  simp only [derives_iff_cov]
  exact meet_iff_trivial _

end Justification

/-! ## 2. Plans on a subject that tests change (`Inquiry.DisturbingTests.AdaptivePlans`) -/

section Plans
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
variable {X E Y : Type*} (M : Model X E Y)

/-- Positions are relations between current states; a test reduces one to its branches. -/
def branches : Red (Pairs X) := fun D U => ∃ e, U = Set.range (M.branch D e)
def pools : Red (Pairs X) := fun D U => ∃ e, U = {M.pooled D e}
def empty : Set (Pairs X) := {D | ¬ occupied D}

theorem separates_nil {D : Pairs X} {u : Unit} : separates D (M.run (.done u)) ↔ D ∈ empty :=
  ⟨fun h ⟨x, x', hd⟩ => h x x' hd rfl, fun h x x' hd => (h ⟨x, x', hd⟩).elim⟩

theorem adaptive_iff_cov (D : Pairs X) : M.adaptive D ↔ Cov (branches M) empty D := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing D with
    | done => exact .done ((separates_nil M).1 ht)
    | ask e k ih =>
      refine .step _ ⟨e, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      exact ih y _ ((M.ask_iff _ _ _).1 ht y)
  · intro h
    induction h with
    | done h => exact ⟨.done (), (separates_nil M).2 h⟩
    | step U hU _ ih =>
      obtain ⟨e, rfl⟩ := hU
      choose k hk using fun y => ih _ ⟨y, rfl⟩
      exact ⟨.ask e k, (M.ask_iff _ _ _).2 hk⟩

theorem fixed_iff_cov (D : Pairs X) : M.fixed D ↔ Cov (pools M) empty D := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing D with
    | nil => exact .done ((separates_nil M).1 hw)
    | cons e w ih => exact .step _ ⟨e, rfl⟩ (by rintro _ rfl; exact ih _ ((M.preset_cons_iff _ _ _).1 hw))
  · intro h
    induction h with
    | done h => exact ⟨[], (separates_nil M).2 h⟩
    | step U hU _ ih =>
      obtain ⟨e, rfl⟩ := hU
      obtain ⟨w, hw⟩ := ih _ rfl
      exact ⟨e :: w, (M.preset_cons_iff _ _ _).2 hw⟩

theorem trap_branches_iff (L : Pairs X → Prop) : Trap (branches M) empty {D | L D} ↔ M.adaptiveTrap L := by
  constructor
  · rintro ⟨h0, h⟩ D hD
    refine ⟨by_contra fun hn => Set.disjoint_left.1 h0 hD hn, fun e => ?_⟩
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := h D hD _ ⟨e, rfl⟩
    exact ⟨y, h⟩
  · refine fun h => ⟨Set.disjoint_left.2 fun D hD hn => hn (h D hD).1, ?_⟩
    rintro D hD _ ⟨e, rfl⟩
    exact ((h D hD).2 e).elim fun y hy => ⟨_, ⟨y, rfl⟩, hy⟩

theorem trap_pools_iff (L : Pairs X → Prop) : Trap (pools M) empty {D | L D} ↔ M.fixedTrap L := by
  constructor
  · rintro ⟨h0, h⟩ D hD
    refine ⟨by_contra fun hn => Set.disjoint_left.1 h0 hD hn, fun e => ?_⟩
    obtain ⟨_, rfl, h⟩ := h D hD _ ⟨e, rfl⟩
    exact h
  · refine fun h => ⟨Set.disjoint_left.2 fun D hD hn => hn (h D hD).1, ?_⟩
    rintro D hD _ ⟨e, rfl⟩
    exact ⟨_, rfl, (h D hD).2 e⟩

/-- Recovers `Model.no_adaptive_iff`. -/
theorem no_adaptive_iff' (D : Pairs X) : ¬ M.adaptive D ↔ ∃ L, M.adaptiveTrap L ∧ L D := by
  rw [adaptive_iff_cov, not_cov_iff]
  exact ⟨fun ⟨L, hD, hL⟩ => ⟨fun C => C ∈ L, (trap_branches_iff M _).1 hL, hD⟩,
    fun ⟨L, hL, hD⟩ => ⟨{C | L C}, hD, (trap_branches_iff M L).2 hL⟩⟩

/-- Recovers `Model.no_fixed_iff`. -/
theorem no_fixed_iff' (D : Pairs X) : ¬ M.fixed D ↔ ∃ L, M.fixedTrap L ∧ L D := by
  rw [fixed_iff_cov, not_cov_iff]
  exact ⟨fun ⟨L, hD, hL⟩ => ⟨fun C => C ∈ L, (trap_pools_iff M _).1 hL, hD⟩,
    fun ⟨L, hL, hD⟩ => ⟨{C | L C}, hD, (trap_pools_iff M L).2 hL⟩⟩

/-- A list settles one of two goals as soon as it settles their union, whatever the goals: with pooled branches
alternatives can be decided in advance (they cannot for `branches`). -/
theorem pools_alternatives (G : Set (Pairs X)) (D : Pairs X) (h : Cov (pools M) G D) : ∃ C ∈ G, Cov (pools M) {C} D :=
  (alternatives_iff _).2 (by rintro s _ ⟨e, rfl⟩; exact ⟨_, rfl, .step _ ⟨e, rfl⟩ fun _ => .done⟩) G D h

/-- Recovers `Model.last_choice`: it is the last position outside the positions that a list settles. -/
theorem last_choice' {D : Pairs X} (ha : M.adaptive D) (hf : ¬ M.fixed D) : ∃ C, M.Reached D C ∧ M.fork C := by
  obtain ⟨C, hb, hC, _, ⟨e, rfl⟩, hU⟩ := Cov.exists_last (G := {C | M.fixed C})
    (((adaptive_iff_cov M D).1 ha).mono fun C hC => (fixed_iff_cov M C).2 (.done hC)) hf
  refine ⟨C, ?_, hC, e, fun y => hU ⟨y, rfl⟩⟩
  clear hC hU
  induction hb with
  | refl => exact .start
  | step U _ hU hu ih => obtain ⟨e, rfl⟩ := hU; obtain ⟨y, rfl⟩ := hu; exact .step ih e y

end Plans

/-! ## 3. Settling a family by tests that leave it alone (`Settling`) -/

section Settling
open Cascade.Settling _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
variable {X Y Z ι O : Type} {t : ι → X → O} {A : Set ι} {Γ : Set X}

def cells (t : ι → X → O) (A : Set ι) : Red (Set X) := fun Γ U => ∃ i ∈ A, U = Set.range (cell t Γ i)

theorem settled_iff_cov (R : X → Y → Prop) :
    (∃ σ : Tree ι O Y, σ.UsesOnly A ∧ settles R t σ Γ) ↔ Cov (cells t A) (mentionSome R) Γ := by
  constructor
  · rintro ⟨σ, hA, hs⟩
    induction σ generalizing Γ with
    | done y => exact .done ⟨y, hs⟩
    | ask i k ih =>
      refine .step _ ⟨i, hA.1, rfl⟩ ?_
      rintro _ ⟨o, rfl⟩
      exact ih o (hA.2 o) (hs o)
  · intro h
    induction h with
    | done h => exact h.elim fun y hy => ⟨.done y, trivial, hy⟩
    | step U hU _ ih =>
      obtain ⟨i, hi, rfl⟩ := hU
      choose k hk using fun o => ih _ ⟨o, rfl⟩
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem cells_persistent : Persistent (cells t A) := by
  rintro Γ _ ⟨i, hi, rfl⟩ Δ hΔ
  refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
  rintro _ ⟨o, rfl⟩
  exact ⟨_, ⟨o, rfl⟩, fun x hx => ⟨hΔ hx.1, hx.2⟩⟩

theorem cells_refining : Refining (cells t A) := by
  rintro Γ _ ⟨i, _, rfl⟩ _ ⟨o, rfl⟩
  exact fun x hx => hx.1

theorem mentionSome_lower (R : X → Y → Prop) : IsLowerSet (mentionSome R) :=
  fun _ _ h ⟨y, hy⟩ => ⟨y, fun x hx => hy x (h hx)⟩

/-- **Two questions together.**  With tests that leave the case alone, two questions that can each be settled can be
settled together, whatever the tests, their number and their outcomes. -/
theorem settled_pair (R : X → Y → Prop) (Q : X → Z → Prop)
    (h : ∃ σ : Tree ι O Y, σ.UsesOnly A ∧ settles R t σ Γ) (k : ∃ σ : Tree ι O Z, σ.UsesOnly A ∧ settles Q t σ Γ) :
    ∃ σ : Tree ι O (Y × Z), σ.UsesOnly A ∧ settles (fun x p => R x p.1 ∧ Q x p.2) t σ Γ := by
  rw [settled_iff_cov] at *
  refine (Cov.inter cells_persistent cells_refining (mentionSome_lower R) (mentionSome_lower Q) h k).mono ?_
  rintro Δ (h : Δ ∈ mentionSome R ∧ Δ ∈ mentionSome Q)
  exact h.1.elim fun y hy => h.2.elim fun z hz => ⟨(y, z), fun x hx => ⟨hy x hx, hz x hx⟩⟩

/-- A family that no accessible test splits and that has no common response traps every strategy, of any depth. -/
theorem not_settled_of_unsplit (R : X → Y → Prop) {Δ : Set X} (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty)
    (hs : ∀ i ∈ A, ∀ x ∈ Δ, ∀ x' ∈ Δ, t i x = t i x') (hR : Δ ∉ mentionSome R) :
    ¬ ∃ σ : Tree ι O Y, σ.UsesOnly A ∧ settles R t σ Γ := by
  rw [settled_iff_cov, not_cov_iff]
  refine ⟨{Γ | Δ ⊆ Γ}, hΔ, Set.disjoint_left.2 fun Γ h hG => hR (mentionSome_lower R h hG), ?_⟩
  rintro Γ h _ ⟨i, hi, rfl⟩
  obtain ⟨d, hd⟩ := hne
  exact ⟨_, ⟨t i d, rfl⟩, fun x hx => ⟨h hx, hs i hi x hx d hd⟩⟩

end Settling

/-! ### Strategies whose success obeys one clause for asking (`Inquiry.DisturbingTests.StrategyTraps`) -/

section Clause
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
variable {S ι O A : Type*} {wins : Tree ι O A → S → Prop} {ok : S → ι → Prop} {next : S → ι → O → S}

theorem wins_iff_cov (ha : ∀ i k s, wins (.ask i k) s ↔ ok s i ∧ ∀ o, wins (k o) (next s i o)) {s : S} :
    (∃ t, wins t s) ↔
      Cov (fun s U => ∃ i, ok s i ∧ U = Set.range (next s i)) {s | ∃ a, wins (.done a) s} s := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing s with
    | done a => exact .done ⟨a, ht⟩
    | ask i k ih =>
      obtain ⟨hi, h⟩ := (ha i k s).1 ht
      exact .step _ ⟨i, hi, rfl⟩ (by rintro _ ⟨o, rfl⟩; exact ih o (h o))
  · intro h
    induction h with
    | done h => exact h.elim fun a h => ⟨_, h⟩
    | step U hU _ ih =>
      obtain ⟨i, hi, rfl⟩ := hU
      choose k hk using fun o => ih _ ⟨o, rfl⟩
      exact ⟨.ask i k, (ha i k _).2 ⟨hi, hk⟩⟩

/-- Recovers `StrategyTraps.forall_not_wins_iff`. -/
theorem forall_not_wins_iff' (ha : ∀ i k s, wins (.ask i k) s ↔ ok s i ∧ ∀ o, wins (k o) (next s i o)) {s : S} :
    (∀ t, ¬ wins t s) ↔
      ∃ C : Set S, s ∈ C ∧ ∀ s ∈ C, (∀ a, ¬ wins (.done a) s) ∧ ∀ i, ok s i → ∃ o, next s i o ∈ C := by
  rw [← not_exists, wins_iff_cov ha, not_cov_iff]
  refine exists_congr fun C => and_congr_right fun _ => ⟨fun ⟨h0, h⟩ s hs => ⟨fun a hw => ?_, fun i hi => ?_⟩,
    fun h => ⟨Set.disjoint_left.2 fun s hs ⟨a, hw⟩ => (h s hs).1 a hw, ?_⟩⟩
  · exact Set.disjoint_left.1 h0 hs ⟨a, hw⟩
  · obtain ⟨_, ⟨o, rfl⟩, ho⟩ := h s hs _ ⟨i, hi, rfl⟩
    exact ⟨o, ho⟩
  · rintro s hs _ ⟨i, hi, rfl⟩
    exact ((h s hs).2 i hi).elim fun o ho => ⟨_, ⟨o, rfl⟩, ho⟩

end Clause

/-! ## 4. The boundary of conjunction: tests that use up what they read -/

section Destructive
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

/-- Two bits.  Either can be read, and reading erases both. -/
def oneShot : Model (Bool × Bool) Bool Bool := ⟨fun e x => if e then x.1 else x.2, fun _ _ => (false, false)⟩

/-- Each bit can be found, and the two together cannot, by any strategy. -/
theorem oneShot_no_pair : oneShot.adaptive (disagreements (fun _ => True) Prod.fst) ∧
    oneShot.adaptive (disagreements (fun _ => True) Prod.snd) ∧
      ¬ oneShot.adaptive (disagreements (fun _ => True) id) := by
  refine ⟨⟨.ask true fun _ => .done (), fun x x' h hr => h.2.2 (by simpa [Model.run, oneShot] using hr)⟩,
    ⟨.ask false fun _ => .done (), fun x x' h hr => h.2.2 (by simpa [Model.run, oneShot] using hr)⟩, ?_⟩
  rw [no_adaptive_iff']
  refine ⟨fun D => D = disagreements (fun _ => True) id ∨ D (false, false) (false, false), ?_, .inl rfl⟩
  rintro D (rfl | h)
  · refine ⟨⟨(true, true), (false, false), trivial, trivial, by decide⟩, fun e => ⟨false, .inr ?_⟩⟩
    cases e
    · exact ⟨(true, false), (false, false), ⟨trivial, trivial, by decide⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨(false, true), (false, false), ⟨trivial, trivial, by decide⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨_, _, h⟩, fun e => ⟨false, .inr ⟨_, _, h, by cases e <;> rfl, by cases e <;> rfl, rfl, rfl⟩⟩⟩

/-- Positions that remember the original state: pairs of an original and a present state. -/
def track {X E Y : Type*} (M : Model X E Y) (P : Set (X × X)) (e : E) (y : Y) : Set (X × X) :=
  {p | ∃ u, (p.1, u) ∈ P ∧ M.read e u = y ∧ M.effect e u = p.2}

def tracks {X E Y : Type*} (M : Model X E Y) : Red (Set (X × X)) := fun P U => ∃ e, U = Set.range (track M P e)

def answered {X Z : Type*} (q : X → Z) : Set (Set (X × X)) := {P | ∀ p ∈ P, ∀ p' ∈ P, q p.1 = q p'.1}

def start {X : Type*} (F : X → Prop) : Set (X × X) := {p | F p.1 ∧ p.2 = p.1}

variable {X E Y Z Z' : Type*} {M : Model X E Y} {F : X → Prop}

/-- Plans for a question about the original state, as settling of positions that remember it. -/
theorem adaptive_iff_tracks (q : X → Z) :
    M.adaptive (disagreements F q) ↔ Cov (tracks M) (answered q) (start F) := by
  let d (P : Set (X × X)) : Pairs X := fun u v => ∃ o o', (o, u) ∈ P ∧ (o', v) ∈ P ∧ q o ≠ q o'
  have hs : d (start F) = disagreements F q := by
    funext u v
    refine propext ⟨?_, fun ⟨h, h', hq⟩ => ⟨u, v, ⟨h, rfl⟩, ⟨h', rfl⟩, hq⟩⟩
    rintro ⟨o, o', ⟨h, hu⟩, ⟨h', hv⟩, hq⟩
    obtain rfl : u = o := hu
    obtain rfl : v = o' := hv
    exact ⟨h, h', hq⟩
  have hb (P : Set (X × X)) (e : E) (y : Y) : M.branch (d P) e y = d (track M P e y) := by
    funext u v
    refine propext ⟨?_, ?_⟩
    · rintro ⟨x, x', ⟨o, o', h, h', hq⟩, h1, h2, h3, h4⟩
      exact ⟨o, o', ⟨x, h, h1, h3⟩, ⟨x', h', h2, h4⟩, hq⟩
    · rintro ⟨o, o', ⟨x, h, h1, h3⟩, ⟨x', h', h2, h4⟩, hq⟩
      exact ⟨x, x', ⟨o, o', h, h', hq⟩, h1, h2, h3, h4⟩
  have hg : d ⁻¹' empty = answered q := by
    ext P
    constructor
    · exact fun h p hp p' hp' => by_contra fun hq => h ⟨p.2, p'.2, p.1, p'.1, hp, hp', hq⟩
    · rintro h ⟨u, v, o, o', hu, hv, hq⟩
      exact hq (h _ hu _ hv)
  rw [adaptive_iff_cov, ← hs, ← hg]
  refine (cov_preimage_iff d ?_ ?_).symm
  · rintro P _ ⟨e, rfl⟩
    refine ⟨_, ⟨e, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, (hb P e y).symm⟩
  · rintro P _ ⟨e, rfl⟩
    refine ⟨_, ⟨e, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, hb P e y⟩

theorem tracks_persistent : Persistent (tracks M) := by
  rintro P _ ⟨e, rfl⟩ P' hP
  refine ⟨_, ⟨e, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨_, ⟨y, rfl⟩, fun p ⟨u, hu, h⟩ => ⟨u, hP hu, h⟩⟩

theorem answered_lower (q : X → Z) : IsLowerSet (answered q) := fun _ _ h k p hp p' hp' => k p (h hp) p' (h hp')

/-- Where the tests are local, two questions about the original state are settled together if each is settled. -/
theorem adaptive_pair (hM : Local (tracks M)) {q : X → Z} {q' : X → Z'} (h : M.adaptive (disagreements F q))
    (k : M.adaptive (disagreements F q')) : M.adaptive (disagreements F fun x => (q x, q' x)) := by
  rw [adaptive_iff_tracks] at *
  rw [← cov_withDown_iff tracks_persistent (answered_lower _)] at *
  refine ((conjunction_iff _).2 hM _ _ (answered_lower q) (answered_lower q') _ h k).mono ?_
  rintro P (⟨h, k⟩ : P ∈ answered q ∧ P ∈ answered q') p hp p' hp'
  exact Prod.ext (h p hp p' hp') (k p hp p' hp')

theorem tracks_local_of_no_effect (h : ∀ e x, M.effect e x = x) : Local (tracks M) := by
  refine local_of_persistent tracks_persistent ?_
  rintro P _ ⟨e, rfl⟩ _ ⟨y, rfl⟩ p ⟨u, hu, _, hp⟩
  rw [h] at hp
  rwa [hp] at hu

/-- Reading that uses up its subject is not local, by the failure above. -/
theorem oneShot_not_local : ¬ Local (tracks oneShot) := fun h =>
  oneShot_no_pair.2.2 (adaptive_pair h oneShot_no_pair.1 oneShot_no_pair.2.1)

end Destructive

end C2

#print axioms C2.isGreatest_not_derives'
#print axioms C2.in_diff_iff_minimal
#print axioms C2.environments_meet_iff
#print axioms C2.no_adaptive_iff'
#print axioms C2.no_fixed_iff'
#print axioms C2.pools_alternatives
#print axioms C2.last_choice'
#print axioms C2.settled_pair
#print axioms C2.not_settled_of_unsplit
#print axioms C2.oneShot_no_pair
#print axioms C2.adaptive_iff_tracks
#print axioms C2.adaptive_pair
#print axioms C2.oneShot_not_local
#print axioms C2.forall_not_wins_iff'
