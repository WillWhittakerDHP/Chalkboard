import CascadeMemory.Choice.Transversal.Redescription
import CascadeMemory.Choice.Transversal.Compactness
import CascadeMemory.Withdrawal.Resolution
import CascadeMemory.Settling.Obstructions.BlockSensitivity
import CascadeMemory.Inquiry.WarrantedDates.Warranted
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.Inquiry.DisturbingTests.LocalCertificateLimits
import CascadeMemory.Inquiry.Menus.SufficientPartitions
import CascadeMemory.Inquiry.EvidenceRestriction.StableDescent
import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Inquiry.Schema.Resolves
import CascadeMemory.Organization.Guarantees.Certification
import CascadeMemory.Matching.Pooling

/-!
# Line C1: what the present definitions of Inquiry already share

No definition of the corpus is changed.  One reading is added (`facts`, an abbreviation): at the situation `x`, a test
`i` with outcomes `t i` supplies the premise "the situation gives the outcome that `x` gives".  With it

* cells of tests are families admitted by premises (`jointCell_eq_fam`, by `rfl`), so the theory of grounds and
  withdrawal applies to test batteries, certificates, strategies and records of disturbing tests (§1, §3, §4);
* conversely a stock of premises is a cell of tests exactly when it is consistent (`exists_jointCell_iff`, §2);
* dates, menus, relational readings, outside users: §5, §6;
* where the reading stops: §7; conjunction, alternatives, restriction: §8.
-/

set_option autoImplicit false

namespace C1

open Cascade Cascade.Support Cascade.Withdrawal
open _root_.Inquiry.Resolution (Issue mentionSome partIssue)
open Cascade.Choice.Transversal (jointCell Sufficient)
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Settling (settles)
open Cascade.Settling.BlockSensitivity (branch leaf)
open Cascade.Choice.Transversal.Redescription (hist prefSet readSeq SeqSufficient)

variable {X Y ι O P : Type}

/-- The premises that tests supply at the situation `x`. -/
abbrev facts (t : ι → X → O) (x : X) : ι → X → Prop := fun i x' => t i x' = t i x

/-! ## 1. A cell of tests is a family admitted by premises -/

theorem jointCell_eq_fam (t : ι → X → O) (J : Set ι) (Γ : Set X) (x : X) :
    jointCell t J Γ x = fam Γ (facts t x) J := rfl

/-- Sufficiency of a battery is warrant, at every situation, by the facts of that situation. -/
theorem sufficient_iff_resolving (R : X → Y → Prop) (t : ι → X → O) (J : Set ι) (Γ : Set X) :
    Sufficient (mentionSome R) t J Γ ↔ ∀ x ∈ Γ, J ∈ Resolving R Γ (facts t x) := Iff.rfl

/-- **Losing tests**: the survival law of `Withdrawal.Core`, transported to test batteries. -/
theorem sufficient_sdiff_iff (R : X → Y → Prop) (t : ι → X → O) {J : Set ι} {Γ : Set X}
    (hJ : ∀ x ∈ Γ, MinComplete (Resolving R Γ (facts t x)) J) (L : Set ι) :
    Sufficient (mentionSome R) t (J \ L) Γ ↔
      ∀ x ∈ Γ, ∃ S ∈ Grounds (Resolving R Γ (facts t x)) J, Disjoint S L :=
  forall₂_congr fun x hx => resolution_survives_iff (hJ x hx) L

theorem finite_grounds (U : Set (Set ι)) (J : Set ι) :
    (∃ F : Finset ι, ↑F ⊆ J ∧ (↑F : Set ι) ∈ U) ↔ ∃ S ∈ Grounds U J, S.Finite := by
  constructor
  · rintro ⟨F, hF, h⟩
    obtain ⟨S, hS, hg⟩ := exists_ground_of_finset U F h
    exact ⟨S, ⟨hS.trans hF, hg⟩, F.finite_toSet.subset hS⟩
  · rintro ⟨S, ⟨hS, hg⟩, hf⟩
    exact ⟨hf.toFinset, by simpa using hS, by simpa using hg.1⟩

/-- **A certificate is a finite ground.** -/
theorem locallyCertified_iff_ground (R : X → Y → Prop) (t : ι → X → O) (J : Set ι) (Γ : Set X) :
    Cascade.Choice.Transversal.Compactness.LocallyCertified (mentionSome R) t J Γ ↔
      ∀ x ∈ Γ, ∃ S ∈ Grounds (Resolving R Γ (facts t x)) J, S.Finite :=
  forall₂_congr fun x _ => finite_grounds (Resolving R Γ (facts t x)) J

/-- The certificates of `BoundedDisturbance`, defined separately, are the same finite grounds. -/
theorem tree_locallyCertified_iff_ground (r : X → ι → O) (Γ : Set X) (J : Set ι) (q : X → Y) :
    Tree.LocallyCertified r Γ J q ↔
      ∀ x ∈ Γ, ∃ S ∈ Grounds (Resolving (fun m a => q m = a) Γ (facts (fun i x => r x i) x)) J, S.Finite := by
  refine forall₂_congr fun x _ => Iff.trans ?_ (finite_grounds _ J)
  refine exists_congr fun S => and_congr_right fun _ => exists_congr fun a => ?_
  exact ⟨fun h m hm => h m hm.1 hm.2, fun h m hm hS => h m ⟨hm, hS⟩⟩

/-! ## 2. Which stocks of premises are cells of tests -/

/-- Testing premises for truth at a situation that satisfies the stock gives the family the stock admits. -/
theorem fam_eq_jointCell {base : Set X} {prem : P → X → Prop} {S : Set P} {m : X} (hm : m ∈ fam base prem S) :
    fam base prem S = jointCell prem S base m := by
  ext m'
  exact and_congr_right fun _ => forall₂_congr fun p hp =>
    ⟨fun h => propext (iff_of_true h (hm.2 p hp)), fun h => h ▸ hm.2 p hp⟩

/-- **The exact boundary**: consistency. -/
theorem exists_jointCell_iff (base : Set X) (prem : P → X → Prop) (S : Set P) :
    (∃ m ∈ base, fam base prem S = jointCell prem S base m) ↔ (fam base prem S).Nonempty :=
  ⟨fun ⟨m, hm, h⟩ => ⟨m, h ▸ ⟨hm, fun _ _ => rfl⟩⟩, fun ⟨m, hm⟩ => ⟨m, hm.1, fam_eq_jointCell hm⟩⟩

/-- On a consistent stock, withdrawal of reports and loss of tests have the same grounds. -/
theorem grounds_eq_of_consistent (R : X → Y → Prop) {base : Set X} {prem : P → X → Prop} {C : Set P} {m : X}
    (hm : m ∈ fam base prem C) :
    Grounds (Resolving R base prem) C = Grounds (Resolving R base (facts prem m)) C := by
  refine grounds_eq_of_future_iff fun E => ?_
  have h : m ∈ fam base prem (C ∩ E) := fam_anti Set.inter_subset_left hm
  change (∃ a, ∀ m' ∈ fam base prem (C ∩ E), R m' a) ↔ ∃ a, ∀ m' ∈ jointCell prem (C ∩ E) base m, R m' a
  rw [fam_eq_jointCell h]

/-- An inconsistent stock resolves every demand with a response; no cell of a possible situation is empty. -/
theorem inconsistent_resolves [Nonempty Y] (R : X → Y → Prop) {base : Set X} {prem : P → X → Prop} {S : Set P}
    (h : fam base prem S = ∅) : S ∈ Resolving R base prem :=
  ⟨Classical.arbitrary Y, fun m hm => by rw [h] at hm; exact hm.elim⟩

/-! ## 3. A strategy is a choice, at each situation, of facts that warrant its response -/

theorem settles_iff_warrants (R : X → Y → Prop) (t : ι → X → O) (σ : Tree ι O Y) (Γ : Set X) :
    settles R t σ Γ ↔ ∀ x ∈ Γ, Warrants R Γ (facts t x) (leaf t σ x) {i | i ∈ branch t σ x} := by
  induction σ generalizing Γ with
  | done y => exact ⟨fun h _ _ m hm => h m hm.1, fun h m hm => h m hm m ⟨hm, fun _ _ => rfl⟩⟩
  | ask i k ih =>
    simp only [settles, ih]
    constructor
    · intro h x hx m hm
      exact h (t i x) x ⟨hx, rfl⟩ m
        ⟨⟨hm.1, hm.2 i List.mem_cons_self⟩, fun j hj => hm.2 j (List.mem_cons_of_mem _ hj)⟩
    · rintro h _ x ⟨hx, rfl⟩ m ⟨⟨hm, hi⟩, hj⟩
      refine h x hx m ⟨hm, fun j hj' => ?_⟩
      rcases List.mem_cons.1 hj' with rfl | hj'
      exacts [hi, hj j hj']

/-- Every branch of a settling strategy contains a ground of the response it ends in. -/
theorem branch_contains_ground {R : X → Y → Prop} {t : ι → X → O} {σ : Tree ι O Y} {Γ : Set X}
    (h : settles R t σ Γ) {x : X} (hx : x ∈ Γ) :
    ∃ S ∈ Grounds (Warranting R Γ (facts t x) (leaf t σ x)) {i | i ∈ branch t σ x}, S.Finite := by
  have hf : {i | i ∈ branch t σ x}.Finite := List.finite_toSet _
  obtain ⟨S, hS, hg⟩ := exists_ground_of_finite (Warranting R Γ (facts t x) (leaf t σ x)) hf
    ((settles_iff_warrants R t σ Γ).1 h x hx)
  exact ⟨S, ⟨hS, hg⟩, hf.subset hS⟩

theorem branch_subset {t : ι → X → O} {A : Set ι} {σ : Tree ι O Y} (h : σ.UsesOnly A) (x : X) :
    ∀ i ∈ branch t σ x, i ∈ A := by
  induction σ with
  | done y => exact fun _ h => by cases h
  | ask i k ih =>
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    exacts [h.1, ih _ (h.2 _) j hj]

/-- Capability 18(b), read as a fact about premises: tests that cannot tell a group apart supply, at each of its
members, only premises true throughout the group, and those exclude nothing in it. -/
theorem no_strategy_on_inseparable {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {Δ : Set X}
    (hs : Settling.Inseparable t A Δ) (hne : Δ.Nonempty) (hR : Δ ∉ mentionSome R) (σ : Tree ι O Y)
    (hσ : σ.UsesOnly A) : ¬ settles R t σ Δ := by
  obtain ⟨x, hx⟩ := hne
  exact fun h => hR ⟨leaf t σ x, fun m hm => (settles_iff_warrants R t σ Δ).1 h x hx m
    ⟨hm, fun i hi => hs i (branch_subset hσ x i hi) m hm x hx⟩⟩

/-- **Grounds everywhere, no procedure**: what a strategy adds to grounds is that one tree finds them. -/
theorem grounds_without_strategy :
    (∀ x : ℕ, ∃ S ∈ Grounds (Resolving (fun m a : ℕ => m = a) Set.univ
        (facts (fun d x => decide (x = d)) x)) Set.univ, S.Finite) ∧
      ¬ ∃ T : Tree ℕ Bool ℕ, settles (fun m a : ℕ => m = a) (fun d x => decide (x = d)) T Set.univ := by
  constructor
  · intro x
    exact (tree_locallyCertified_iff_ground _ _ _ _).1
      Inquiry.DisturbingTests.BoundedDisturbance.LocalCertificates.eq_locallyCertified x trivial
  · rintro ⟨T, hT⟩
    have hu (T : Tree ℕ Bool ℕ) : T.UsesOnly Set.univ := by
      induction T with
      | done => trivial
      | ask d k ih => exact ⟨trivial, ih⟩
    exact Inquiry.DisturbingTests.BoundedDisturbance.LocalCertificates.eq_no_tree
      ⟨T, hu T, fun x hx => ((Settling.settles_iff_run _ _ T _).1 hT x hx).symm⟩

/-! ## 4. Disturbing tests: the record is a stock of facts about the original situation -/

theorem prefSet_finite (σ : List ι) : (prefSet σ).Finite := by
  induction σ with
  | nil => exact Set.finite_empty
  | cons i σ ih => exact (ih.image _).insert _

/-- **Losing entries of the record** of a course already performed. -/
theorem record_loss_iff (R : X → Y → Prop) (r : ι → X → O) (e : ι → X → X) (σ : List ι) (Γ : Set X)
    (L : Set (List ι × ι)) :
    Sufficient (mentionSome R) (hist r e) (prefSet σ \ L) Γ ↔
      ∀ x ∈ Γ, ∃ S ∈ Grounds (Resolving R Γ (facts (hist r e) x)) (prefSet σ), Disjoint S L :=
  sufficient_sdiff_iff R _ (fun _ _ => minComplete_of_finite _ (prefSet_finite σ)) L

namespace Armed
/-- `false` arms and reads nothing; `true` reads the bit if armed. -/
def r (i : Bool) (x : Bool × Bool) : Bool := i && x.1 && x.2
def e (i : Bool) (x : Bool × Bool) : Bool × Bool := (!i || x.1, x.2)
def Γ : Set (Bool × Bool) := {x | x.1 = false}
abbrev R (x : Bool × Bool) (b : Bool) : Prop := x.2 = b

/-- **Losing the report of a test is not omitting the test.** -/
theorem lost_report_not_omitted_test :
    Sufficient (mentionSome R) (hist r e) (prefSet [false, true] \ {([], false)}) Γ ∧
      ¬ SeqSufficient r e (mentionSome R) [true] Γ := by
  constructor
  · rintro ⟨a, b⟩ ha
    refine ⟨b, fun ⟨a', b'⟩ ⟨ha', h⟩ => ?_⟩
    have h1 := h ([false], true) ⟨by simp [prefSet], by simp⟩
    simpa [hist, r, e, Cascade.Inquiry.DisturbingTests.AdaptivePlans.after] using h1
  · intro h
    obtain ⟨b, hb⟩ := h (false, false) rfl
    have h0 : false = b := hb (false, false) ⟨rfl, rfl⟩
    have h1 : true = b := hb (false, true) ⟨rfl, rfl⟩
    exact absurd (h1.trans h0.symm) (by decide)
end Armed

/-! ## 5. Pairs, menus, relational readings, dates -/

open Cascade.Inquiry.Issues.MentionSome (PairwiseWitnessed Tri Tri_not_pairwiseWitnessed mentionSome_down)
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Pairs separates)

/-- The states that contain no pair of `D`. -/
def alike (D : Pairs X) : Issue X := {S | ∀ x ∈ S, ∀ y ∈ S, ¬ D x y}

/-- `separates`, on which `Model.fixed` and `Model.adaptive` rest, says that every cell of the record resolves
`alike D`. -/
theorem separates_iff_cells (D : Pairs X) (record : X → O) :
    separates D record ↔ ∀ c, {x | record x = c} ∈ alike D :=
  ⟨fun h _ x hx y hy hd => h x y hd (hx.trans hy.symm), fun h x y hd he => h (record y) x he y rfl hd⟩

/-- **The reach of the pair calculus**: exactly the pairwise witnessed questions. -/
theorem exists_pairs_iff {I : Issue X} (hI : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) :
    (∃ D, I = alike D) ↔ PairwiseWitnessed I := by
  constructor
  · rintro ⟨D, rfl⟩ Γ h x hx y hy
    exact h x hx y hy x (by simp) y (by simp)
  · refine fun h => ⟨fun x y => ({x, y} : Set X) ∉ I, Set.ext fun S => ⟨fun hS x hx y hy hn => ?_, fun hS => ?_⟩⟩
    · exact hn (hI S _ (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) hS)
    · exact h S fun x hx y hy => not_not.1 (hS x hx y hy)

theorem triangle_has_no_pairs : ¬ ∃ D, mentionSome Tri = alike D :=
  fun h => Tri_not_pairwiseWitnessed ((exists_pairs_iff (mentionSome_down Tri)).1 h)

/-- A partition is sufficient for a menu when each of its classes resolves "which control serves all of it?". -/
theorem menu_sufficient_iff {K : Type} (H : K → Set X) (s : Setoid X) :
    Cascade.Inquiry.Menus.SufficientPartitions.Sufficient H s ↔
      ∀ x, {y | s x y} ∈ mentionSome (fun y m => y ∈ H m) := Iff.rfl

/-- A relational reading `o` is the premise "the situation can give `o`"; each leaves at most one answer iff each such
premise resolves the question. -/
theorem allResolve_iff_resolving [Nonempty Y] (Adm : X → Prop) (Q : X → O → Prop) (q : X → Y) :
    Cascade.Inquiry.Schema.Bridge.Rel.AllResolve Adm Q q ↔
      ∀ o, {o} ∈ Resolving (fun m a => q m = a) {w | Adm w} (fun o w => Q w o) := by
  constructor
  · intro h o
    by_cases ho : ∃ w, Adm w ∧ Q w o
    · obtain ⟨w, hw, hQ⟩ := ho
      exact ⟨q w, fun m hm => h o _ _ ⟨m, hm.1, rfl, hm.2 o rfl⟩ ⟨w, hw, rfl, hQ⟩⟩
    · exact ⟨Classical.arbitrary Y, fun m hm => (ho ⟨m, hm.1, hm.2 o rfl⟩).elim⟩
  · rintro h o a a' ⟨w, hw, rfl, hQ⟩ ⟨w', hw', rfl, hQ'⟩
    obtain ⟨b, hb⟩ := h o
    exact (hb w ⟨hw, by rintro _ rfl; exact hQ⟩).trans (hb w' ⟨hw', by rintro _ rfl; exact hQ'⟩).symm

/-- `ExtDet` of `EvidenceRestriction` is the same condition, with outside parts as readings. -/
theorem extDet_iff_allResolve (Q : X → O → Prop) (q : X → Y) :
    Cascade.Inquiry.EvidenceRestriction.StableDescent.ExtDet Q q ↔
      Cascade.Inquiry.Schema.Bridge.Rel.AllResolve (fun _ => True) Q q := by
  constructor
  · rintro h o a a' ⟨w, -, rfl, hQ⟩ ⟨w', -, rfl, hQ'⟩; exact h w w' o hQ hQ'
  · exact fun h x x' y hx hx' => h y _ _ ⟨x, trivial, rfl, hx⟩ ⟨x', trivial, rfl, hx'⟩

open Cascade.Inquiry.WarrantedDates (warranted needed)

/-- Warranted dates are the common acceptable responses, dates being the responses. -/
theorem warranted_eq_up (H : Set X) (C : X → Y → Prop) : warranted H C = Organization.Incidence.up C H := rfl

/-- **The dates for which the withdrawn reports are needed** are those all of whose grounds the withdrawal meets. -/
theorem mem_needed_iff {base : Set X} {prem : P → X → Prop} {C : X → Y → Prop} {S L : Set P} {d : Y}
    (hS : MinComplete (Warranting C base prem d) S) :
    d ∈ needed (fam base prem S) (fam base prem (S \ L)) C ↔
      Warrants C base prem d S ∧ ∀ G ∈ Grounds (Warranting C base prem d) S, (G ∩ L).Nonempty :=
  and_congr_right fun _ => dies_iff (isUpperSet_warranting d) hS L

/-! ## 6. Two users outside Inquiry -/

/-- **Organization.**  Instruments `J` certify compliance at `h` iff their facts at `h` warrant "no duty is breached". -/
theorem certifies_iff_warrants {D : Type} (duty : D → Set X) (Γ : Set X) (t : ι → X → O) (J : Set ι) (h : X) :
    Cascade.Organization.Guarantees.Certifies duty Γ (fun x (i : J) => t i x) (fun i : J => t i h) ↔
      Warrants (fun x (_ : Unit) => Cascade.Organization.Guarantees.breaches duty x = ∅) Γ (facts t h) () J :=
  ⟨fun hc m hm => hc m hm.1 (funext fun i => hm.2 i i.2),
    fun hw m hm he => hw m ⟨hm, fun i hi => congrFun he ⟨i, hi⟩⟩⟩

/-- So a certificate of compliance survives the loss of instruments `L` iff one of its grounds avoids them. -/
theorem certifies_survives_iff {D : Type} (duty : D → Set X) (Γ : Set X) (t : ι → X → O) {J : Set ι}
    (hJ : J.Finite) (L : Set ι) (h : X) :
    Cascade.Organization.Guarantees.Certifies duty Γ (fun x (i : (J \ L : Set ι)) => t i x) (fun i => t i h) ↔
      ∃ S ∈ Grounds (Warranting (fun x (_ : Unit) => Cascade.Organization.Guarantees.breaches duty x = ∅) Γ
        (facts t h) ()) J, Disjoint S L :=
  (certifies_iff_warrants duty Γ t (J \ L) h).trans (response_survives_iff () (minComplete_of_finite _ hJ) L)

/-- **Matching.**  A pair occurring in every account that consistent grounds leave stays so after a withdrawal iff a
ground for it is left. -/
theorem matching_warranted_survives_iff {base : Set (X → Y)} {prem : P → (X → Y) → Prop} {S : Set P}
    (hS : S.Finite) (hne : (fam base prem S).Nonempty) (a : X) (b : Y) (L : Set P) :
    Cascade.Matching.Pooling.Warranted (fam base prem (S \ L)) a b ↔
      ∃ G ∈ Grounds (Warranting (fun f b => f a = b) base prem b) S, Disjoint G L :=
  (and_iff_right (hne.mono (fam_anti Set.sdiff_subset))).trans
    (response_survives_iff b (minComplete_of_finite _ hS) L)

/-! ## 7. Where the reading stops -/

section Dependence
open Cascade.Inquiry.Revision

/-- Withdrawing a source removes the entries that rest on it: the survival law holds with that larger withdrawal. -/
theorem withdraw_resolves_iff (R : X → Y → Prop) (I : Cascade.Inquiry.Revision.Inquiry X P) (hI : I.active.Finite)
    (W : Set P) :
    (I.withdraw W).fam ∈ mentionSome R ↔
      ∃ S ∈ Grounds (Resolving R I.base I.content) I.active, Disjoint S {t | ∃ s ∈ W, I.Depends t s} := by
  rw [← resolution_survives_iff (minComplete_of_finite _ hI)]
  have : (I.withdraw W).active = I.active \ {t | ∃ s ∈ W, I.Depends t s} := by
    ext t; simp [Inquiry.withdraw]
  change (∃ a, ∀ m ∈ fam I.base I.content (I.withdraw W).active, R m a) ↔ _
  rw [this]; rfl

/-- What rests on what is a datum of its own: same base, contents and entries, hence the same resolving sets for every
demand, and different families after one withdrawal. -/
theorem grounds_do_not_fix_dependence :
    (∀ (Y : Type) (R : Bool → Y → Prop), Resolving R Copy.indep.base Copy.indep.content =
        Resolving R Copy.copied.base Copy.copied.content) ∧ Copy.indep.active = Copy.copied.active ∧
      (Copy.indep.withdraw {0}).fam ≠ (Copy.copied.withdraw {0}).fam := by
  refine ⟨fun _ _ => rfl, rfl, ?_⟩
  rw [Copy.copy_vs_independent.2.2.2.2.1, Copy.copy_vs_independent.2.2.2.2.2]
  exact fun h => absurd (h ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)
end Dependence

section Present
open Cascade.Inquiry.DisturbingTests.AdaptivePlans

/-- After a fixed list, a question about the present is one about the original, pulled back along that list. -/
theorem settlesPresent_preset_iff (M : Model X ι O) (F : Set X) (R : X → Y → Prop) (w : List ι) :
    M.SettlesPresent F (mentionSome R) (preset w) ↔
      SeqSufficient M.read M.effect (mentionSome fun x => R (after M.effect w x)) w F := by
  refine forall₂_congr fun x _ => exists_congr fun a => ?_
  simp only [Model.presentCell, Set.forall_mem_image, Model.asks_preset]
  rfl

/-- **The question moves with the course**: no one question about the original is settled by just those lists that
settle this question about the present. -/
theorem no_single_original_question :
    ∃ (M : Model Bool Unit Unit), ¬ ∃ J : Issue Bool, ∀ w,
      M.SettlesPresent Set.univ (partIssue (id : Bool → Bool)) (preset w) ↔
        SeqSufficient M.read M.effect J w Set.univ := by
  let M : Model Bool Unit Unit := ⟨fun _ _ => (), fun _ _ => false⟩
  refine ⟨M, fun ⟨J, hJ⟩ => ?_⟩
  have h1 : M.SettlesPresent Set.univ (partIssue (id : Bool → Bool)) (preset [()]) := by
    rw [Model.settlesPresent_partIssue_iff]; intros; rfl
  have h0 : ¬ M.SettlesPresent Set.univ (partIssue (id : Bool → Bool)) (preset []) := by
    rw [Model.settlesPresent_partIssue_iff]
    exact fun h => absurd (h true trivial false trivial rfl) (by simp [M, Model.asks, preset, Model.final])
  refine h0 ((hJ []).2 fun x hx => ?_)
  have := (hJ [()]).1 h1 x hx
  convert this using 1
  ext y
  simp [Cascade.Choice.Transversal.Redescription.seqCell, readSeq, preset, Model.run, M]
end Present

/-! ### In an adaptive inquiry the choice of a test is itself evidence -/
namespace ChoiceSpeaks
abbrev S := Bool × Bool × Bool
def t (i : Fin 3) (x : S) : Bool := ![x.1, x.2.1, x.2.2] i
/-- Read the first bit; then read the second or the third according to it; answer the first. -/
def σ : Tree (Fin 3) Bool Bool := .ask 0 fun a => .ask (if a then 1 else 2) fun _ => .done a
abbrev R (x : S) (b : Bool) : Prop := x.1 = b

/-- `σ` settles the question.  Without the first report the remaining facts warrant the response nowhere; yet which test
came second still tells the answer.  So the facts of a branch are not all that an adaptive record says. -/
theorem choice_is_evidence :
    settles R t σ Set.univ ∧
      (∀ x, ¬ Warrants R Set.univ (facts t x) (leaf t σ x) ({i | i ∈ branch t σ x} \ {0})) ∧
      ∀ x y, (branch t σ x).tail = (branch t σ y).tail → x.1 = y.1 := by
  refine ⟨(Settling.settles_iff_run _ _ _ _).2 fun x _ => rfl, fun x h => ?_, by decide⟩
  have := h (!x.1, x.2) ⟨trivial, fun i hi => by
    obtain ⟨-, h0⟩ := hi
    fin_cases i
    exacts [(h0 rfl).elim, rfl, rfl]⟩
  have hl : leaf t σ x = x.1 := rfl
  rw [hl] at this
  revert this; cases x.1 <;> simp [R]
end ChoiceSpeaks

/-! ## 8. Operations -/

/-- Conjunction of demands is intersection of resolving sets, without any hypothesis. -/
theorem resolving_and {Y' : Type} (R : X → Y → Prop) (R' : X → Y' → Prop) (base : Set X) (prem : P → X → Prop) :
    Resolving (fun x (p : Y × Y') => R x p.1 ∧ R' x p.2) base prem =
      Resolving R base prem ∩ Resolving R' base prem :=
  Set.ext fun _ => ⟨fun ⟨p, h⟩ => ⟨⟨p.1, fun m hm => (h m hm).1⟩, p.2, fun m hm => (h m hm).2⟩,
    fun ⟨⟨a, h⟩, b, h'⟩ => ⟨(a, b), fun m hm => ⟨h m hm, h' m hm⟩⟩⟩

/-- Offering the responses of two demands side by side is union. -/
theorem resolving_or {Y' : Type} (R : X → Y → Prop) (R' : X → Y' → Prop) (base : Set X) (prem : P → X → Prop) :
    Resolving (fun x => Sum.elim (R x) (R' x)) base prem = Resolving R base prem ∪ Resolving R' base prem :=
  Set.ext fun _ => ⟨fun | ⟨.inl a, h⟩ => .inl ⟨a, h⟩ | ⟨.inr b, h⟩ => .inr ⟨b, h⟩,
    fun | .inl ⟨a, h⟩ => ⟨.inl a, h⟩ | .inr ⟨b, h⟩ => ⟨.inr b, h⟩⟩

/-- Restriction composes. -/
theorem fam_union (base : Set X) (prem : P → X → Prop) (S T : Set P) :
    fam base prem (S ∪ T) = fam (fam base prem S) prem T :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1, fun p hp => h.2 p (.inl hp)⟩, fun p hp => h.2 p (.inr hp)⟩,
    fun h => ⟨h.1.1, fun p hp => hp.elim (h.1.2 p) (h.2 p)⟩⟩

namespace OneShot
/-- Two bits; reading either clears both. -/
def r (i : Bool) (x : Bool × Bool) : Bool := if i then x.2 else x.1
def e (_ : Bool) (_ : Bool × Bool) : Bool × Bool := (false, false)

/-- **Conjunction is not kept when tests disturb**: each bit is settled by a list and the two together by none.
(`resolving_and` still holds of each record; what fails is performing both courses on one subject.) -/
theorem conjunction_fails :
    SeqSufficient r e (mentionSome fun (x : Bool × Bool) b => x.1 = b) [false] Set.univ ∧
      SeqSufficient r e (mentionSome fun (x : Bool × Bool) b => x.2 = b) [true] Set.univ ∧
      ∀ w, ¬ SeqSufficient r e (mentionSome fun (x p : Bool × Bool) => x = p) w Set.univ := by
  refine ⟨fun x _ => ⟨x.1, fun m hm => ?_⟩, fun x _ => ⟨x.2, fun m hm => ?_⟩, fun w h => ?_⟩
  · exact (List.cons.inj hm.2).1
  · exact (List.cons.inj hm.2).1
  · have key : ∃ y, y ≠ (false, false) ∧ readSeq r e w y = readSeq r e w (false, false) := by
      cases w with
      | nil => exact ⟨(true, true), by decide, rfl⟩
      | cons i w => cases i
                    · exact ⟨(false, true), by decide, rfl⟩
                    · exact ⟨(true, false), by decide, rfl⟩
    obtain ⟨y, hy, he⟩ := key
    obtain ⟨p, hp⟩ := h (false, false) trivial
    exact hy ((hp y ⟨trivial, he⟩).trans (hp _ ⟨trivial, rfl⟩).symm)
end OneShot

end C1

#print axioms C1.jointCell_eq_fam
#print axioms C1.sufficient_iff_resolving
#print axioms C1.sufficient_sdiff_iff
#print axioms C1.locallyCertified_iff_ground
#print axioms C1.tree_locallyCertified_iff_ground
#print axioms C1.exists_jointCell_iff
#print axioms C1.grounds_eq_of_consistent
#print axioms C1.inconsistent_resolves
#print axioms C1.settles_iff_warrants
#print axioms C1.branch_contains_ground
#print axioms C1.no_strategy_on_inseparable
#print axioms C1.grounds_without_strategy
#print axioms C1.record_loss_iff
#print axioms C1.Armed.lost_report_not_omitted_test
#print axioms C1.separates_iff_cells
#print axioms C1.exists_pairs_iff
#print axioms C1.triangle_has_no_pairs
#print axioms C1.menu_sufficient_iff
#print axioms C1.allResolve_iff_resolving
#print axioms C1.extDet_iff_allResolve
#print axioms C1.warranted_eq_up
#print axioms C1.mem_needed_iff
#print axioms C1.certifies_iff_warrants
#print axioms C1.certifies_survives_iff
#print axioms C1.matching_warranted_survives_iff
#print axioms C1.withdraw_resolves_iff
#print axioms C1.grounds_do_not_fix_dependence
#print axioms C1.settlesPresent_preset_iff
#print axioms C1.no_single_original_question
#print axioms C1.ChoiceSpeaks.choice_is_evidence
#print axioms C1.resolving_and
#print axioms C1.resolving_or
#print axioms C1.fam_union
#print axioms C1.OneShot.conjunction_fails
