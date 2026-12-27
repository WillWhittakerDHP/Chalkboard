import Premises
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.Inquiry.Issues.PartitionDecomposition
import CascadeMemory.Inquiry.Issues.ResidualPairs
import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Inquiry.Schema.RelationalContext
import CascadeMemory.Inquiry.Schema.Silence
import CascadeMemory.Inquiry.RestrictionFutures.Limits.AddedSituation
import CascadeMemory.Choice.Transversal.Covers
import CascadeMemory.Choice.Transversal.SufficiencyQueries
import CascadeMemory.Choice.Transversal.RecordSubfamilies
import CascadeMemory.Choice.Transversal.QuestionTrees
import CascadeMemory.Choice.Describability.AgreeSets
import CascadeMemory.Choice.Describability.AllowanceThreshold
import CascadeMemory.Choice.Describability.Obstructions
import CascadeMemory.Support.Resolution.ObstructionCatalogue
import CascadeMemory.Settling.Strategies.Residue
import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Settling.Obstructions.ChangingAccess
import CascadeMemory.Settling.Remedies.RecurringTests
import CascadeMemory.Settling.Remedies.SuppliedHypotheses
import CascadeMemory.Family.Hull.ResponseSets
import CascadeMemory.Family.Hull.Limits.Restriction
import CascadeMemory.Organization.Occupancy.LosingLinks
import CascadeMemory.State.Observation.ForgettingWords

/-! # Adapters: the original definitions read as premises.  The imported modules hold the definitions; no theorem of the
sample is used (see the reuse check). -/

set_option autoImplicit false

namespace B3

open Cascade Cascade.Support Cascade.Withdrawal
open _root_.Inquiry.Resolution (Issue mentionSome partIssue)

variable {M A B C P O ι X Y : Type}

/-! ## Static readings -/

theorem down (R : M → A → Prop) : ∀ S T : Set M, T ⊆ S → S ∈ mentionSome R → T ∈ mentionSome R :=
  fun _ _ h => resolved_mono h

theorem down_part (q : M → A) : ∀ S T : Set M, T ⊆ S → S ∈ partIssue q → T ∈ partIssue q :=
  down fun m a => q m = a

open Cascade.Choice.Transversal (Sufficient jointCell)

/-- A battery is sufficient iff at each situation its facts resolve. -/
theorem sufficient_iff (I : Issue M) (t : ι → M → O) (J : Set ι) (Γ : Set M) :
    Sufficient I t J Γ ↔ ∀ x ∈ Γ, fam Γ (facts t x) J ∈ I := Iff.rfl

theorem sufficient_part (q : M → A) (t : ι → M → O) (J : Set ι) (Γ : Set M) :
    Sufficient (partIssue q) t J Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := battery_iff q t J Γ

theorem sufficient_more {I : Issue M} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) {t : ι → M → O} {J K : Set ι} (h : J ⊆ K)
    {Γ : Set M} (hJ : Sufficient I t J Γ) : Sufficient I t K Γ :=
  fun x hx => hI (fam Γ (facts t x) J) (fam Γ (facts t x) K) (fun _ hy => ⟨hy.1, fun i hi => hy.2 i (h hi)⟩) (hJ x hx)

open Cascade.Inquiry.Schema.Bridge in
/-- `AllResolve`: situations that can give one report agree. -/
theorem allResolve_iff {Adm : M → Prop} {can : M → O → Prop} {q : M → A} :
    Rel.AllResolve Adm can q ↔ ∀ o, ∀ x, Adm x → ∀ y, Adm y → can x o → can y o → q x = q y := by
  constructor
  · exact fun h o x hx y hy h1 h2 => h o _ _ ⟨x, hx, rfl, h1⟩ ⟨y, hy, rfl, h2⟩
  · rintro h o _ _ ⟨x, hx, rfl, h1⟩ ⟨y, hy, rfl, h2⟩
    exact h o x hx y hy h1 h2

/-- A function is the reading that can give one report. -/
theorem resolves_iff_reports {Γ : Set M} {o : M → O} {q : M → A} :
    Cascade.Observation.Resolves Γ o q ↔ ∀ c, ∀ x ∈ Γ, ∀ y ∈ Γ, o x = c → o y = c → q x = q y :=
  ⟨fun h _ x hx y hy h1 h2 => h x hx y hy (h1.trans h2.symm), fun h x hx y hy e => h _ x hx y hy e rfl⟩

theorem resolves_iff_cells [Nonempty A] {Γ : Set M} {o : M → O} {q : M → A} :
    Cascade.Observation.Resolves Γ o q ↔ ∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q := by
  rw [resolves_iff_reports]
  exact forall_congr' fun c => Iff.trans ⟨fun h x hx y hy => h x hx.1 y hy.1 hx.2 hy.2,
    fun h x hx y hy h1 h2 => h x ⟨hx, h1⟩ y ⟨hy, h2⟩⟩ resolved_iff_alike.symm

/-- Excluding every pair of different answers leaves one answer, whatever the pairs are called. -/
theorem no_pair_left (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) [Nonempty B] :
    fam base prem S ∈ mentionSome (fun m b => q m = b) ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y := resolved_iff_alike

/-- An unresolved demand with a block for every unresolved part, and premises that exclude. -/
theorem excludes_blocks_iff {I : Issue M} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) {base : Set M}
    (hc : Cascade.Inquiry.RestrictionFutures.ObsComplete I base) (prem : P → M → Prop) (S : Set P) :
    Excludes (Cascade.Inquiry.RestrictionFutures.Obs I base)
      (Cascade.Support.Resolution.ObstructionCatalogue.obsPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ I := by
  rw [resolved_iff_excludes hI hc]
  constructor
  · intro h K hK hb
    by_contra hn
    push Not at hn
    exact h K ⟨⟨hK, hb⟩, fun p hp m hm => hn m hm p hp⟩ trivial
  · rintro h K ⟨⟨hK, hb⟩, hp⟩ -
    obtain ⟨m, hm, p, hpS, hn⟩ := h K hK hb
    exact hn (hp p hpS m hm)

/-! ## Procedures -/

section procedures
open Cascade.Settling Cascade.Settling.Remedies
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

theorem resolved_orAmong {R : X → Y → Prop} {k : ℕ∞} {Δ : Set X} :
    Δ ∈ mentionSome (orAmong R k) ↔ Δ ∈ mentionSome R ∨ Δ.encard ≤ k := by
  constructor
  · rintro ⟨y | C, h⟩
    · exact .inl ⟨y, h⟩
    · rcases Δ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact .inr (by simp)
      · exact .inr ((Set.encard_le_encard fun y hy => (h y hy).1).trans (h x hx).2)
  · rintro (⟨y, h⟩ | h)
    exacts [⟨.inl y, h⟩, ⟨.inr Δ, fun x hx => ⟨hx, h⟩⟩]

theorem get_orAmong (R : X → Y → Prop) (k : ℕ∞) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) :
    Settleable (orAmong R k) t A n Γ ↔ Get (fun Δ => Δ ∈ mentionSome R ∨ Δ.encard ≤ k) t A n Γ := by
  rw [settleable_iff_get]; simp only [resolved_orAmong]

/-- With finitely many outcomes of each permitted test, allowances for the outcomes have a common bound. -/
theorem go_bound {Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q}
    (h : ∀ q, ∀ i ∈ acc q, (Set.range (t i)).Finite) (s : Q × Set X) (i : ι) (hi : i ∈ acc s.1)
    (ho : ∀ o, ∃ n, Go (· ∈ mentionSome R) t acc next n (next s.1 i o, cell t s.2 i o)) :
    ∃ m, ∀ o, Go (· ∈ mentionSome R) t acc next m (next s.1 i o, cell t s.2 i o) := by
  choose n hn using ho
  obtain ⟨m, hm⟩ := ((h s.1 i hi).image n).bddAbove
  refine ⟨m, fun o => ?_⟩
  by_cases hr : o ∈ Set.range (t i)
  · exact (hn o).mono (hm ⟨o, hr, rfl⟩)
  · have : Nonempty O := ⟨o⟩
    obtain ⟨_, y, -⟩ := (hn o).exists_done
    exact can_of_done ⟨y, fun x hx => (hr ⟨x, hx.2⟩).elim⟩ m

open Cascade.Choice.Transversal Cascade.Choice.Transversal.Allowance in
/-- The families at the leaves of a question tree are resolved iff the tree divides every unresolved group. -/
theorem leaves_resolved_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (τ : Tree ι O Unit) (Γ : Set X) :
    Leaves (fun _ Γ => Γ ∈ mentionSome R) t τ Γ ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t τ S := by
  induction τ generalizing Γ with
  | done =>
    constructor
    · exact fun h S hS _ hn => hn (resolved_mono hS h)
    · intro h
      by_contra hn
      refine h Γ subset_rfl (Set.nonempty_iff_ne_empty.2 ?_) hn
      rintro rfl
      exact hn ⟨Classical.arbitrary Y, fun _ h => h.elim⟩
  | ask i k ih =>
    constructor
    · exact fun h S hS hne hn => .inr fun o ho => (ih o _).1 (h o) S (fun x hx => ⟨hS hx, ho x hx⟩) hne hn
    · refine fun h o => (ih o _).2 fun S hS hne hn => ?_
      rcases h S (fun x hx => (hS hx).1) hne hn with ⟨x, hx, y, hy, hxy⟩ | h
      exacts [(hxy ((hS hx).2.trans (hS hy).2.symm)).elim, h o fun x hx => (hS hx).2]

end procedures

/-! ## Disturbing tests -/

section disturbing
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
variable {E : Type}

theorem present_iff {D : Model X E Y} {F : Set X} {f : X → A} {t : Tree E Y} :
    D.SettlesPresent F (partIssue f) t ↔ ∀ x ∈ F, ∀ y ∈ F, D.run t x = D.run t y →
      f (D.final (D.asks t x) x) = f (D.final (D.asks t y) y) := by
  refine forall₂_congr fun x hx => (resolved_at (S := D.presentCell F t x) (x := D.final (D.asks t x) x) ⟨x, ⟨hx, rfl⟩, rfl⟩).trans ?_
  exact ⟨fun h y hy e => (h _ ⟨y, ⟨hy, e.symm⟩, rfl⟩).symm, by rintro h _ ⟨y, ⟨hy, e⟩, rfl⟩; exact (h y hy e.symm).symm⟩

theorem lasting_part (eff : E → X → X) (f : X → A) :
    lasting eff (partIssue f) = partIssue fun x w => f (after eff w x) :=
  Set.ext fun S => (lasting_iff_joint eff S).trans (exists_congr fun _ => forall₂_congr fun _ _ => funext_iff.symm)

theorem lasting_present_iff {D : Model X E Y} {F : Set X} {f : X → A} {t : Tree E Y} :
    D.SettlesPresent F (lasting D.effect (partIssue f)) t ↔ ∀ x ∈ F, ∀ y ∈ F, D.run t x = D.run t y →
      ∀ u, f (D.final u (D.final (D.asks t x) x)) = f (D.final u (D.final (D.asks t y) y)) := by
  rw [lasting_part, present_iff]
  exact forall₂_congr fun x _ => forall₂_congr fun y _ => imp_congr_right fun _ => funext_iff

theorem parted_settles {D : Model X E Y} {F : Finset X} {f : X → A} {w : List E}
    (h : ∀ x ∈ F, ∀ y ∈ F, Parted D f w x y) :
    D.SettlesPresent F (lasting D.effect (partIssue f)) (preset w) := by
  rw [lasting_present_iff]
  intro x hx y hy hr u
  rw [asks_list, asks_list]
  exact congrArg Prod.snd (congrFun (h x hx y hy hr) u)

/-- **Shadows.**  If a map of situations is respected by the tests performed, no reading along the course shows it. -/
theorem course_of_shadow {D : Model X E Y} {c : X → X} {ok : E → Prop}
    (h : ∀ e, ok e → ∀ x, D.read e (c x) = D.read e x ∧ D.effect e (c x) = c (D.effect e x)) (t : Tree E Y) (x : X)
    (ht : ∀ e ∈ D.asks t x, ok e) :
    D.run t (c x) = D.run t x ∧ D.asks t (c x) = D.asks t x ∧
      D.final (D.asks t x) (c x) = c (D.final (D.asks t x) x) := by
  induction t generalizing x with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ask e k ih =>
    obtain ⟨he, ht⟩ := List.forall_mem_cons.1 ht
    obtain ⟨hr, hc⟩ := h e he x
    obtain ⟨h1, h2, h3⟩ := ih _ _ ht
    refine ⟨?_, ?_, ?_⟩
    · simp only [Model.run, hr, hc, h1]
    · simp only [Model.asks, hr, hc, h2]
    · change D.final _ (D.effect e (c x)) = _
      rw [hc]; exact h3

end disturbing

/-! ## Covers -/

section covers
open Cascade.Choice.Transversal

theorem greedy_length {α ι : Type*} {S : ι → Set α} {B : Finset ι} {l : List ι} {P : Finset α}
    (hl : Greedy S P l) (hB : ∀ a ∈ P, ∃ j ∈ B, a ∈ S j) :
    (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card := by
  classical
  induction l generalizing P with
  | nil =>
    have := Real.log_natCast_nonneg P.card
    simp only [List.length_nil, Nat.cast_zero]
    positivity
  | cons i l ih =>
    obtain ⟨⟨a, ha, hai⟩, hmax, hl⟩ := hl
    have ih := ih hl fun a ha => hB a (Finset.mem_filter.1 ha).1
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ S i)
    have hcov : P.card ≤ B.card * (P.filter (· ∈ S i)).card := by
      refine (Finset.card_le_card (t := B.biUnion fun j => P.filter (· ∈ S j)) fun a ha => ?_).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hmax j)
      obtain ⟨j, hj, h⟩ := hB a ha
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨ha, h⟩⟩
    have hP : 0 < P.card := Finset.card_pos.2 ⟨a, ha⟩
    have hk : 0 < B.card := Nat.pos_of_mul_pos_right (hP.trans_le hcov)
    have hlog := Real.log_natCast_nonneg P.card
    have hk' : (1 : ℝ) ≤ B.card := by exact_mod_cast hk
    rcases Nat.eq_zero_or_pos (P.filter (· ∉ S i)).card with h0 | h0
    · have : l = [] := by
        cases l with
        | nil => rfl
        | cons j l => obtain ⟨⟨b, hb, -⟩, -⟩ := hl; rw [Finset.card_eq_zero.1 h0] at hb; simp at hb
      subst this
      simp only [List.length_singleton, Nat.cast_one]
      nlinarith
    · generalize (P.filter (· ∈ S i)).card = c at *
      generalize (P.filter (· ∉ S i)).card = m at *
      generalize P.card = n at *
      have hn' : (0 : ℝ) < n := by exact_mod_cast hP
      have hm' : (0 : ℝ) < m := by exact_mod_cast h0
      have hs : (c : ℝ) + m = n := by exact_mod_cast hsum
      have hc : (n : ℝ) ≤ B.card * c := by exact_mod_cast hcov
      have h1 : Real.log m - Real.log n ≤ m / n - 1 := by
        rw [← Real.log_div hm'.ne' hn'.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
      have h2 : (1 : ℝ) ≤ (1 - m / n) * B.card := by
        rw [one_sub_div hn'.ne', div_mul_eq_mul_div, le_div_iff₀ hn']; nlinarith
      push_cast [List.length_cons]
      nlinarith

theorem greedy_extend {α ι : Type*} {S : ι → Set α} {l : List ι} {P : Finset α} (hl : Greedy S P l)
    (hS : ∀ a ∈ P, ∃ j, a ∈ S j) : ∃ l', Greedy S P (l ++ l') ∧ ∀ a ∈ P, ∃ j ∈ l ++ l', a ∈ S j := by
  classical
  -- a first member `i` followed by a good list for the rest is a good list
  have glue (P : Finset α) (i : ι) (l : List ι) (h : ∀ a ∈ P.filter (· ∉ S i), ∃ j ∈ l, a ∈ S j) :
      ∀ a ∈ P, ∃ j ∈ i :: l, a ∈ S j := fun a ha => by
    by_cases hi : a ∈ S i
    · exact ⟨i, by simp, hi⟩
    · exact (h a (Finset.mem_filter.2 ⟨ha, hi⟩)).imp fun j hj => ⟨List.mem_cons_of_mem _ hj.1, hj.2⟩
  induction l generalizing P with
  | cons i l ih =>
    obtain ⟨l', hg, hc⟩ := ih hl.2.2 fun a ha => hS a (Finset.mem_filter.1 ha).1
    exact ⟨l', ⟨hl.1, hl.2.1, hg⟩, glue P i _ hc⟩
  | nil =>
    clear hl
    induction P using Finset.strongInduction with
    | H P ih =>
      obtain rfl | ⟨a, ha⟩ := P.eq_empty_or_nonempty
      · exact ⟨[], trivial, by simp⟩
      obtain ⟨j, hj⟩ := hS a ha
      obtain ⟨i, -, hi⟩ := WellFounded.has_min (measure fun j => P.card - (P.filter (· ∈ S j)).card).wf Set.univ ⟨j, trivial⟩
      have hmax (k) : (P.filter (· ∈ S k)).card ≤ (P.filter (· ∈ S i)).card := by
        have h1 : ¬ (P.card - (P.filter (· ∈ S k)).card < P.card - (P.filter (· ∈ S i)).card) := hi k trivial
        have := Finset.card_filter_le P (· ∈ S k)
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.1 ((Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hj⟩⟩).trans_le (hmax j))
      obtain ⟨hbP, hbi⟩ := Finset.mem_filter.1 hb
      obtain ⟨l', hg, hc⟩ := ih (P.filter (· ∉ S i)) (Finset.filter_ssubset.2 ⟨b, hbP, by simpa using hbi⟩)
        fun a ha => hS a (Finset.mem_filter.1 ha).1
      exact ⟨i :: l', ⟨⟨b, hbP, hbi⟩, hmax, hg⟩, glue P i _ hc⟩

theorem separated_iff (f : X → O) (x y : X) : s(x, y) ∈ separatedPairs f ↔ f x ≠ f y := by simp [separatedPairs]

theorem confused_iff (q : X → A) (Γ : Finset X) (x y : X) :
    s(x, y) ∈ confusedPairs q Γ ↔ (x ∈ Γ ∧ y ∈ Γ) ∧ q x ≠ q y :=
  by classical exact Finset.mem_filter.trans (and_congr Finset.mk_mem_sym2_iff (separated_iff q x y))

theorem sufficient_iff_pairs_met (q : X → A) (t : ι → X → O) (J : Set ι) (Γ : Finset X) :
    Sufficient (partIssue q) t J Γ ↔ ∀ z ∈ confusedPairs q Γ, ∃ i ∈ J, z ∈ separatedPairs (t i) := by
  rw [sufficient_part]
  constructor
  · intro h z
    induction z with | _ x y =>
    simpa only [confused_iff, separated_iff] using fun hz => h x hz.1.1 y hz.1.2 hz.2
  · intro h x hx y hy hq
    simpa only [separated_iff] using h s(x, y) ((confused_iff q Γ x y).2 ⟨⟨hx, hy⟩, hq⟩)

end covers

/-! ## Organizations under demands that lose links: the facts about organizations that the sample needs -/

section links
open Cascade.Organization.Occupancy.LosingLinks Cascade.Inquiry.DisturbingTests.AdaptivePlans Cascade.Reference
variable {I ε : Type} [Preorder I] {st : ε → I} {key : ε → Key} {move : ε → Prop → ℕ → ℕ} {loses : ε → Prop}

theorem unlinked {o : Org} {X ℓ b : ℕ} : (inEffect o ∅).holds (.reaches X ℓ) b ↔ o.atoms.constituent X b := by
  classical
  constructor
  · rintro ⟨h, y, a, h1, h2, h3, k, -, w⟩
    cases w with
    | nil => exact ⟨h, y, h3, h1, h2⟩
    | snoc _ he => exact absurd (Finset.mem_filter.1 (Finset.mem_toList.1 he)).2 (Set.notMem_empty _)
  · rintro ⟨h, y, h3, h1, h2⟩
    exact ⟨h, y, _, h1, h2, h3, 0, Nat.zero_le _, .nil _⟩

/-- `cut m` is a shadow for the tests in states not at or below `m`. -/
theorem cut_shadow (m : I) (e : ε) (h : ¬ st e ≤ m) (x : Links I × ℕ) :
    (probing st key move loses).read e (cut m x) = (probing st key move loses).read e x ∧
      (probing st key move loses).effect e (cut m x) = cut m ((probing st key move loses).effect e x) := by
  have hon : (cut m x).1.on (st e) = x.1.on (st e) := Set.ext fun a => and_iff_left h
  have hr : (probing st key move loses).read e (cut m x) = (probing st key move loses).read e x := by
    change (inEffect x.1.org ((cut m x).1.on (st e))).holds _ _ = _
    rw [hon]
    rfl
  refine ⟨hr, Prod.ext ?_ (congrArg (move e · x.2) hr)⟩
  change (⟨x.1.org, _⟩ : Links I) = ⟨x.1.org, _⟩
  congr 1
  funext i
  ext a
  change (a ∈ (cut m x).1.on i ∧ (loses e → a ∈ (cut m x).1.on (st e))) ↔ _
  rw [hon]
  change (a ∈ x.1.on i ∧ ¬ i ≤ m) ∧ _ ↔ (a ∈ x.1.on i ∧ (loses e → a ∈ x.1.on (st e))) ∧ ¬ i ≤ m
  tauto

omit [Preorder I] in
theorem org_kept (w : List ε) (z : Links I × ℕ) (c X : ℕ) :
    ((probing st key move loses).final w z).1.org.atoms.constituent X c ↔ z.1.org.atoms.constituent X c := by
  induction w generalizing z with
  | nil => rfl
  | cons e w ih => exact (ih _).trans Iff.rfl

omit [Preorder I] in
theorem links_left (w : List ε) (x : Links I × ℕ) : (losing st key).final w x =
    (⟨x.1.org, fun i => {a | a ∈ x.1.on i ∧ ∀ e ∈ w, a ∈ x.1.on (st e)}⟩, x.2) := by
  induction w generalizing x with
  | nil => simp [Model.final, after]
  | cons e w ih =>
    change (losing st key).final w ((losing st key).effect e x) = _
    rw [ih]
    refine Prod.ext ?_ rfl
    change (⟨x.1.org, _⟩ : Links I) = ⟨x.1.org, _⟩
    congr 1
    funext i
    ext a
    change ((a ∈ x.1.on i ∧ (True → a ∈ x.1.on (st e))) ∧ ∀ e' ∈ w, a ∈ x.1.on (st e') ∧ (True → a ∈ x.1.on (st e))) ↔
      (a ∈ x.1.on i ∧ ∀ e' ∈ e :: w, a ∈ x.1.on (st e'))
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1, h.1.2 trivial, fun e' he => (h.2 e' he).1⟩,
      fun h => ⟨⟨h.1, fun _ => h.2.1⟩, fun e' he => ⟨h.2.2 e' he, fun _ => h.2.1⟩⟩⟩

end links

end B3
