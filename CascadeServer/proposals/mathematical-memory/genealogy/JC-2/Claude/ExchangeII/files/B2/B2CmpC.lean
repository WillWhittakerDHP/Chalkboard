import B2Group
import B2CmpB
import Cascade.Observation
import CascadeMemory.Choice.Describability.AgreeSets
import CascadeMemory.Choice.Describability.AllowanceThreshold
import CascadeMemory.Choice.Describability.Obstructions
import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Choice.Transversal.Covers
import CascadeMemory.Choice.Transversal.QuestionTrees
import CascadeMemory.Choice.Transversal.RecordSubfamilies
import CascadeMemory.Choice.Transversal.SufficiencyQueries
import CascadeMemory.Family.Hull.Limits.Restriction
import CascadeMemory.Family.Hull.ResponseSets
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.Inquiry.Issues.MentionSome
import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Inquiry.Issues.PartitionDecomposition
import CascadeMemory.Inquiry.Issues.ResidualPairs
import CascadeMemory.Inquiry.RestrictionFutures.Limits.AddedSituation
import CascadeMemory.Inquiry.Schema.RelationalContext
import CascadeMemory.Inquiry.Schema.Residual
import CascadeMemory.Inquiry.Schema.Resolves
import CascadeMemory.Inquiry.Schema.Silence
import CascadeMemory.Organization.Occupancy.LosingLinks
import CascadeMemory.Settling.Obstructions.ChangingAccess
import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Settling.Remedies.RecurringTests
import CascadeMemory.Settling.Remedies.SuppliedHypotheses
import CascadeMemory.Settling.Strategies.Residue
import CascadeMemory.State.Observation.ForgettingWords
import CascadeMemory.Support.Resolution.ObstructionCatalogue
import Inquiry.Resolution
set_option autoImplicit false

/-! # Comparison, part C: the sample items that need groups of any size, or strategies over undisturbing tests, from
stage 2 (and a few of them, marked, on stage 1 demands only). -/
namespace RivalCompare
open Rival
open Inquiry.Resolution Cascade.Settling Cascade.Settling.Remedies
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Inquiry.Issues.MentionSome (IsObstruction)
open Cascade.Inquiry.RestrictionFutures (Obs ObsComplete Delta)
open Cascade.Support (fam Excludes)
open Cascade.Support.Resolution.ObstructionCatalogue (obsPrem pairPrem)

/-! ## Adapters -/
section
variable {X Y ι O Q P : Type}

theorem mem_some {R : X → Y → Prop} {K : Set X} : K ∈ mentionSome R ↔ K ∉ answers R := not_not.symm
theorem mem_some_met {R : X → Y → Prop} {K : Set X} : K ∈ mentionSome R ↔ Met (answers R) K :=
  mem_some.trans (met_iff (answers_upper R)).symm
theorem empty_not [Nonempty Y] (R : X → Y → Prop) : ∅ ∉ answers R := fun h => h ⟨Classical.arbitrary Y, by simp⟩

theorem within_from_eq {acc : Q → Set ι} {next : Q → ι → O → Q} (σ : Tree ι O Y) : ∀ (q : Q) (n : ℕ),
    Tree.WithinFrom acc next q σ n ↔ Allowed acc next q (toPlan σ) n := by
  induction σ with
  | done y => exact fun _ n => by cases n <;> exact Iff.rfl
  | ask i k ih =>
    rintro q (_ | n)
    · exact Iff.rfl
    · exact and_congr_right fun _ => forall_congr' fun o => ih o _ _
theorem within_eq {A : Set ι} (σ : Tree ι O Y) : ∀ n : ℕ, Tree.Within A σ n ↔ Allowed (always A) stay () (toPlan σ) n := by
  induction σ with
  | done y => exact fun n => by cases n <;> exact Iff.rfl
  | ask i k ih =>
    rintro (_ | n)
    · exact Iff.rfl
    · exact and_congr_right fun _ => forall_congr' fun o => ih o _
theorem settles_eq {R : X → Y → Prop} {t : ι → X → O} (σ : Tree ι O Y) : ∀ Γ, settles R t σ Γ ↔ Right R t (toPlan σ) Γ := by
  induction σ with
  | done y => exact fun _ => Iff.rfl
  | ask i k ih => exact fun Γ => forall_congr' fun o => ih o _

theorem from_eq {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q} {n : ℕ} {Γ : Set X} :
    SettleableFrom R t acc next q n Γ ↔ Can t acc next (answers R) q n Γ := by
  rw [← right_iff_can]
  constructor
  · rintro ⟨σ, h, k⟩; exact ⟨toPlan σ, (within_from_eq σ _ _).1 h, (settles_eq σ _).1 k⟩
  · rintro ⟨p, h, k⟩
    exact ⟨ofPlan p, (within_from_eq _ _ _).2 (by rwa [to_of]), (settles_eq _ _).2 (by rwa [to_of])⟩
theorem can_eq {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} :
    Settleable R t A n Γ ↔ Can t (always A) stay (answers R) () n Γ := by
  rw [← right_iff_can]
  constructor
  · rintro ⟨σ, h, k⟩; exact ⟨toPlan σ, (within_eq σ _).1 h, (settles_eq σ _).1 k⟩
  · rintro ⟨p, h, k⟩; exact ⟨ofPlan p, (within_eq _ _).2 (by rwa [to_of]), (settles_eq _ _).2 (by rwa [to_of])⟩

theorem or_eq (R : X → Y → Prop) (k : ℕ∞) : answers (orAmong R k) = above k (answers R) := answers_orList R k
theorem residue_eq {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} :
    residue R t A n Γ = leftOver t (always A) stay (answers R) () n Γ := by
  unfold residue leftOver; simp only [can_eq, or_eq]

theorem obstruction_eq {R : X → Y → Prop} {K : Set X} : IsObstruction (mentionSome R) K ↔ Least (answers R) K :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => mem_some)
theorem complete_eq {R : X → Y → Prop} {Γ : Set X} : ObsComplete (mentionSome R) Γ ↔ HasLeast (answers R) Γ := by
  refine forall₂_congr fun K _ => ?_
  rw [mem_some, not_not]
  exact imp_congr_right fun _ => exists_congr fun L => and_congr_right fun _ => obstruction_eq
theorem function_answers [Nonempty Y] (q : X → Y) : answers (fun x y => q x = y) = pairs (seen q) := answers_function q
theorem pairs_least {D : Rival.Dist X} (hr : ∀ x, ¬ D x x) (Γ : Set X) : HasLeast (pairs D) Γ :=
  fun K _ ⟨x, hx, y, hy, d⟩ => ⟨{x, y}, by rintro z (rfl | rfl) <;> assumption, (least_pairs hr _).2 ⟨x, y, d, rfl⟩⟩
theorem seen_irrefl (q : X → Y) : ∀ x, ¬ seen q x x := fun _ h => h rfl
theorem excludes_eq {R : X → Y → Prop} {base : Set X} (hc : HasLeast (answers R) base) (prem : P → X → Prop) (S : Set P) :
    Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔ Met (answers R) (held base prem S) := by
  rw [met_held_iff hc]
  constructor
  · intro h K i l
    by_contra n
    exact h K ⟨⟨i, obstruction_eq.2 l⟩, fun p hp m hm => by_contra fun k => n ⟨m, hm, p, hp, k⟩⟩ trivial
  · rintro h K ⟨⟨i, l⟩, k⟩ -
    obtain ⟨m, hm, p, hp, n⟩ := h K i (obstruction_eq.1 l)
    exact n (k p hp m hm)
end

/-! ## Smallest unresolved groups, and grounds -/

theorem mentionSome_down : ∀ {M A : Type} (R : M → A → Prop) (s t : Set M), t ⊆ s → s ∈ mentionSome R → t ∈ mentionSome R :=
  fun R _ _ i h => mem_some.2 fun k => mem_some.1 h (answers_upper R i k)

theorem allBut_kWitnessed_iff : ∀ n k : ℕ, Cascade.Inquiry.Issues.ObstructionBreaking.KWitnessed k
    (mentionSome (Cascade.Inquiry.Issues.ObstructionBreaking.AllBut (W := Fin n))) ↔ n ≤ k := by
  intro n k
  refine Iff.trans ?_ ((allBut_arity n k).trans Nat.cast_le)
  refine forall_congr' fun Γ => ?_
  rw [← not_imp_not]
  simp only [not_forall]
  refine imp_congr Iff.rfl (exists_congr fun T => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩

theorem graph_obsBase_iff : ∀ {M B : Type} [Nonempty B] (q : M → B) (base O : Set M),
    O ∈ Obs (mentionSome fun m b => q m = b) base ↔ ∃ x y, x ∈ base ∧ y ∈ base ∧ q x ≠ q y ∧ O = {x, y} := by
  intro M B _ q base O
  refine (and_congr_right fun _ => obstruction_eq).trans ?_
  rw [function_answers, least_pairs (seen_irrefl q)]
  constructor
  · rintro ⟨i, x, y, d, rfl⟩; exact ⟨x, y, i (by simp), i (by simp), d, rfl⟩
  · rintro ⟨x, y, hx, hy, d, rfl⟩; exact ⟨by rintro z (rfl | rfl) <;> assumption, x, y, d, rfl⟩

theorem graph_excl {M B P : Type} [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    Excludes (Obs (mentionSome fun m b => q m = b) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      Quiet (fam base prem S) (seen q) := by
  rw [excludes_eq (by rw [function_answers]; exact pairs_least (seen_irrefl q) _), function_answers, met_pairs]; rfl

theorem graph_obsExcludes_iff : ∀ {M B P : Type} [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P),
    Excludes (Obs (mentionSome fun m b => q m = b) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y :=
  fun q base prem S => (graph_excl q base prem S).trans (forall₄_congr fun _ _ _ _ => not_not)

theorem graph_obs_eq_pair : ∀ {M B P : Type} [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P),
    (Excludes (Obs (mentionSome fun m b => q m = b) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S) ∧
    (Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome fun m b => q m = b) := by
  intro M B P _ q base prem S
  have h : Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔ Quiet (fam base prem S) (seen q) := by
    constructor
    · exact fun h x hx y hy d => h (x, y) ⟨⟨hx.1, hy.1, d⟩, fun p hp => ⟨hx.2 p hp, hy.2 p hp⟩⟩ trivial
    · rintro h ⟨x, y⟩ ⟨⟨hx, hy, d⟩, k⟩ -
      exact h x ⟨hx, fun p hp => (k p hp).1⟩ y ⟨hy, fun p hp => (k p hp).2⟩ d
  exact ⟨(graph_excl q base prem S).trans h.symm, h.trans (mem_part (f := q)).symm⟩

theorem pExcludes_iff_forall_obs : ∀ {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ} (J : Set ι),
    Excludes (Delta f D) Cascade.Support.Relevance.pairPrem (fun _ => ()) Set.univ J ↔
      ∀ c ∈ D, Excludes (Obs (mentionSome fun x b => f x = b) D) (obsPrem fun i x => x i = c i) (fun _ => ()) Set.univ J := by
  intro ι β γ D f J
  have h : ∀ c ∈ D, (Excludes (Obs (mentionSome fun x b => f x = b) D) (obsPrem fun i x => x i = c i) (fun _ => ())
      Set.univ J ↔ Quiet (fam D (fun i x => x i = c i) J) (seen f)) := fun c _ =>
    have : Nonempty γ := ⟨f c⟩; graph_excl f D _ J
  rw [forall₂_congr h]
  constructor
  · intro h c _ x hx y hy d
    exact h (x, y) ⟨⟨hx.1, hy.1, d⟩, fun i hi => (hx.2 i hi).trans (hy.2 i hi).symm⟩ trivial
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, d⟩, k⟩ -
    exact h y hy x ⟨hx, k⟩ y ⟨hy, fun _ _ => rfl⟩ d

theorem resolves_iff_hits : ∀ {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop),
    ObsComplete (mentionSome R) base → ∀ S : Set P, fam base prem S ∈ mentionSome R ↔
      ∀ O ⊆ base, IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
  intro M A P R base prem hc S
  refine mem_some_met.trans ((met_held_iff (complete_eq.1 hc) prem S).trans ?_)
  exact forall₂_congr fun O _ => imp_congr_left obstruction_eq.symm

theorem perResponse_eq_obstruction : ∀ {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop),
    ObsComplete (mentionSome R) base → ∀ C : Set P,
      {S | S ⊆ C ∧ ∃ a, ∀ m ∈ base, ¬ R m a → (S ∩ Cascade.Support.Transversals.viol prem C m).Nonempty} =
        {S | S ⊆ C ∧ ∀ O ∈ Obs (mentionSome R) base, (S ∩ ⋃ m ∈ O, Cascade.Support.Transversals.viol prem C m).Nonempty} := by
  intro M A P R base prem hc C
  ext S
  refine and_congr_right fun hS => ?_
  have h := resolves_iff_hits R base prem hc S
  constructor
  · rintro ⟨a, k⟩ O ⟨i, l⟩
    obtain ⟨m, hm, p, hp, n⟩ := h.1 ⟨a, fun m hm => by_contra fun n => by
      obtain ⟨p, hp, -, c⟩ := k m hm.1 n; exact c (hm.2 p hp)⟩ O i l
    exact ⟨p, hp, Set.mem_biUnion hm ⟨hS hp, n⟩⟩
  · intro k
    obtain ⟨a, ha⟩ := h.2 fun O i l => by
      obtain ⟨p, hp, c⟩ := k O ⟨i, l⟩
      obtain ⟨m, hm, c⟩ := Set.mem_iUnion₂.1 c
      exact ⟨m, hm, p, hp, c.2⟩
    refine ⟨a, fun m hm n => by_contra fun c => n (ha m ⟨hm, fun p hp => by_contra fun d => c ⟨p, hp, hS hp, d⟩⟩)⟩

theorem restrictions_decided_iff : ∀ {M A : Type} (R : M → A → Prop) (Γ : Set M),
    (∀ Δ ⊆ Γ, Δ.Nonempty → (Δ ∈ mentionSome R ↔ (Organization.Incidence.up R Γ).Nonempty)) ↔
      (Organization.Incidence.up R Γ).Nonempty ∨ Organization.Incidence.exImg R Γ = ∅ := by
  intro M A R Γ
  have hu : (Organization.Incidence.up R Γ).Nonempty ↔ Γ ∉ answers R := mem_some
  have he : Organization.Incidence.exImg R Γ = ∅ ↔ ∀ m ∈ Γ, {m} ∈ answers R := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact ⟨fun h m hm ⟨a, k⟩ => h a ⟨m, hm, k m rfl⟩, fun h a ⟨m, hm, k⟩ => h m hm ⟨a, by rintro _ rfl; exact k⟩⟩
  simp only [hu, he, mem_some]
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun k m hm => not_not.1 fun n => k ((h {m} ?_ ⟨m, rfl⟩).1 n)
    rintro _ rfl; exact hm
  · rintro (h | h) Δ i ⟨m, hm⟩
    · exact iff_of_true (fun k => h (answers_upper R i k)) h
    · have : ∀ K : Set M, m ∈ K → K ∈ answers R := fun K hK =>
        answers_upper R (Set.singleton_subset_iff.2 hK) (h m (i hm))
      exact iff_of_false (fun k => k (this _ hm)) fun k => k (this _ (i hm))

theorem hull_does_not_update : ∃ F G : Set (Set Bool), Cascade.Family.hull F = Cascade.Family.hull G ∧
    (F \ {{true}} ∈ mentionSome fun (S : Set Bool) (a : Bool) => a ∈ S) ∧
      (G \ {{true}} ∉ mentionSome fun (S : Set Bool) (a : Bool) => a ∈ S) ∧
        Cascade.Family.hull (F \ {{true}}) ≠ Cascade.Family.hull (G \ {{true}}) := by
  have ne : ({false} : Set Bool) ≠ {true} := by simp
  have ne' : (∅ : Set Bool) ≠ {true} := (Set.singleton_ne_empty true).symm
  refine ⟨{{true}, {false}}, {{true}, {false}, ∅}, ?_, ⟨false, ?_⟩, ?_, fun h => ?_⟩
  · have h1 : ⋂₀ ({{true}, {false}} : Set (Set Bool)) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x h =>
      absurd ((h {true} (.inl rfl)).symm.trans (h {false} (.inr rfl))) (by decide)
    have h2 : ⋂₀ ({{true}, {false}, ∅} : Set (Set Bool)) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x h =>
      h ∅ (.inr (.inr rfl))
    refine Prod.ext (congrArg OrderDual.toDual (h1.trans h2.symm)) (Set.ext fun x => ?_)
    constructor
    · rintro ⟨S, hS, hx⟩; exact ⟨S, hS.imp id .inl, hx⟩
    · rintro ⟨S, rfl | rfl | rfl, hx⟩
      exacts [⟨_, .inl rfl, hx⟩, ⟨_, .inr rfl, hx⟩, hx.elim]
  · rintro S ⟨rfl | rfl, h⟩; exacts [absurd rfl h, rfl]
  · rintro ⟨a, h⟩; exact h ∅ ⟨.inr (.inr rfl), ne'⟩
  · have h := congrArg (fun z => OrderDual.ofDual z.1) h
    have h1 : false ∈ ⋂₀ (({{true}, {false}} : Set (Set Bool)) \ {{true}}) := by
      rintro S ⟨rfl | rfl, h⟩; exacts [absurd rfl h, rfl]
    have h : ⋂₀ (({{true}, {false}} : Set (Set Bool)) \ {{true}}) = ⋂₀ (({{true}, {false}, ∅} : Set (Set Bool)) \ {{true}}) := h
    rw [h] at h1
    exact h1 ∅ ⟨.inr (.inr rfl), ne'⟩

/-! ## Strategies -/

theorem settleable_iff_no_obstruction : ∀ {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Finset ι)
    (Γ : Set X), (∃ n, Settleable R t ↑A n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t ↑A Δ → Δ ∈ mentionSome R := by
  intro X Y ι O _ R t A Γ
  simp only [can_eq]
  rw [unbounded_iff (empty_not R)]
  refine forall₃_congr fun Δ _ _ => imp_congr ?_ mem_some.symm
  exact forall₂_congr fun i _ => ⟨fun h x hx y hy => by_contra fun e => h ⟨x, hx, y, hy, e⟩, fun h ⟨x, hx, y, hy, e⟩ => e (h x hx y hy)⟩

theorem residue_le_iff : ∀ {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} {k : ℕ∞},
    residue R t A n Γ ≤ k ↔ Settleable (orAmong R k) t A n Γ := by
  intros; rw [residue_eq, leftOver_le_iff, can_eq, or_eq]

theorem residue_eq_zero_iff : ∀ {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}
    [Nonempty Y], residue R t A n Γ = 0 ↔ Settleable R t A n Γ := by
  intros; rw [residue_eq, leftOver_zero_iff (empty_not _), can_eq]

theorem settleableOn_of_recurs : ∀ {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {T : ℕ → Set ι} {U : Set ι} {n : ℕ}
    {Γ : Set X} {W m : ℕ}, (∀ d, (T d).Nonempty) → (∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w)) →
      n * (W + 1) ≤ m → Settleable R t U n Γ → SettleableOn R t T m Γ := by
  intro X Y ι O R t T U n Γ W m hT hU hm h
  have h := can_mono hm (can_of_recurs hT hU 0 (can_eq.1 h))
  have shift : ∀ (m d : ℕ) (Δ : Set X), Can t T (fun d _ _ => d + 1) (answers R) d m Δ →
      Can t (fun T : ℕ → Set ι => T 0) (fun T _ _ d => T (d + 1)) (answers R) (fun e => T (d + e)) m Δ := by
    intro m
    induction m with
    | zero => exact fun d Δ h => can_zero.2 (can_zero.1 h)
    | succ m ih =>
      intro d Δ h
      refine can_succ.2 ((can_succ.1 h).imp id fun ⟨i, hi, k⟩ => ⟨i, hi, fun o => ?_⟩)
      have := ih _ _ (k o)
      convert this using 3; omega
  have := shift m 0 Γ h
  simp only [Nat.zero_add] at this
  exact from_eq.2 this

theorem forall_not_settleableFrom_iff : ∀ {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι}
    {next : Q → ι → O → Q} {q : Q} {Γ : Set X}, (∀ q, ∀ i ∈ acc q, (Set.range (t i)).Finite) →
      ((∀ n, ¬ SettleableFrom R t acc next q n Γ) ↔ ∃ C : Set (Q × Set X), (q, Γ) ∈ C ∧ ∀ s ∈ C,
        s.2 ∉ mentionSome R ∧ ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, Cascade.Settling.cell t s.2 i o) ∈ C) := by
  intro X Y ι O Q R t acc next q Γ hf
  simp only [from_eq, mem_some_met]; exact never_iff hf

theorem settleable_iff_exists_splitOnRoute : ∀ {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (n : ℕ) (Γ : Set X), Settleable R t A n Γ ↔ ∃ τ : Tree ι O Unit, Tree.Within A τ n ∧
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → Cascade.Choice.Transversal.Allowance.splitOnRoute t τ S := by
  intro X Y ι O _ R t A n Γ
  have hb : ∀ (τ : Tree ι O Unit) (S : Set X), Cascade.Choice.Transversal.Allowance.splitOnRoute t τ S ↔ Breaks t (toPlan τ) S := by
    intro τ; induction τ with
    | done _ => exact fun _ => Iff.rfl
    | ask i k ih => exact fun S => or_congr Iff.rfl (forall_congr' fun o => imp_congr_right fun _ => ih o S)
  have hs : ∀ τ : Tree ι O Unit, (∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R →
      Cascade.Choice.Transversal.Allowance.splitOnRoute t τ S) ↔ Sat t (answers R) (toPlan τ) Γ := by
    refine fun τ => forall₂_congr fun S _ => ⟨fun h d => (hb τ S).1 (h (Set.nonempty_iff_ne_empty.2 fun e =>
      empty_not R (e ▸ d)) d), fun h _ d => (hb τ S).2 (h d)⟩
  rw [can_eq]
  constructor
  · rintro ⟨p, h, k⟩; exact ⟨ofPlan p, (within_eq _ _).2 (by rwa [to_of]), (hs _).2 (by rwa [to_of])⟩
  · rintro ⟨τ, h, k⟩; exact ⟨toPlan τ, (within_eq _ _).1 h, (hs τ).1 k⟩

theorem exists_report_zero_iff_cover : ∀ {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    (Γ : Set X) (k : ℕ∞), (∃ (β : Type) (f : X → β), ReportSuffices R t A 0 Γ f ∧ (f '' Γ).encard ≤ k) ↔
      ∃ S : Set Y, S.encard ≤ k ∧ ∀ x ∈ Γ, ∃ y ∈ S, R x y := by
  classical
  intro X Y ι O _ R t A Γ k
  simp only [ReportSuffices, can_eq, can_zero, ← mem_some_met]
  constructor
  · rintro ⟨β, f, h, hk⟩
    choose y hy using h
    exact ⟨y '' (f '' Γ), (Set.encard_image_le _ _).trans hk, fun x hx => ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy _ x ⟨hx, rfl⟩⟩⟩
  · rintro ⟨S, hk, h⟩
    choose! g hg using h
    exact ⟨Y, g, fun b => ⟨b, fun x hx => hx.2 ▸ (hg x hx.1).2⟩,
      (Set.encard_le_encard (by rintro _ ⟨x, hx, rfl⟩; exact (hg x hx).1)).trans hk⟩

/-! ## Three examples, all with demands of stage 1 -/

open scoped Classical in
theorem not_settleable_indicators : ∀ {X : Type} {n : ℕ} {S : Finset X}, n + 1 < S.card →
    ¬ Settleable Eq (fun (p : X → Bool) x => p x) (Set.range fun a x => decide (x = a)) n ↑S := by
  intro X n S h k
  obtain ⟨x, -⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have : Nonempty X := ⟨x⟩
  have e : answers (Eq : X → X → Prop) = pairs fun x y => x ≠ y := answers_function id
  rw [can_eq, e] at k
  exact one_at_a_time le_rfl h k

theorem duplicated_settleable_one_iff : ∀ J : Set (Fin 3),
    Settleable Cascade.Choice.Describability.Examples.DuplicatedCase.R
      Cascade.Choice.Describability.Examples.DuplicatedCase.t J 1 Set.univ ↔ 2 ∈ J := by
  open Cascade.Choice.Describability.Examples.DuplicatedCase in
  intro J
  have e : answers R = pairs (seen c) := answers_function c
  rw [can_eq, e]
  constructor
  · intro h
    rcases can_succ.1 h with m | ⟨i, hi, k⟩
    · exact absurd (met_pairs.1 m 0 trivial 1 trivial) (not_not.2 (by unfold seen; decide))
    · simp only [can_zero, met_pairs] at k
      fin_cases i
      · exact absurd (k 0 1 ⟨trivial, by decide⟩ 2 ⟨trivial, by decide⟩) (not_not.2 (by unfold seen; decide))
      · exact absurd (k 0 0 ⟨trivial, by decide⟩ 2 ⟨trivial, by decide⟩) (not_not.2 (by unfold seen; decide))
      · exact hi
  · intro h
    refine can_succ.2 (.inr ⟨2, h, fun o => can_zero.2 (met_pairs.2 ?_)⟩)
    rintro x ⟨-, rfl⟩ y ⟨-, k⟩ d
    have : ∀ x y : Fin 4, t 2 y = t 2 x → c x = c y := by decide
    exact d (this x y k)

theorem shared_polarity : type_of% @Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests.shared_polarity := by
  open Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests in
  intro H t Q
  have hH : ∀ c : Case2, c ∈ H ↔ (c.1 ^^ c.2.1) = ((inst2 () c).1 ^^ (inst2 () c).2) := by
    change ∀ c : Bool × Bool × Bool × Bool, c.2.2.1 = c.2.2.2 ↔ (c.1 ^^ c.2.1) = ((c.1 ^^ c.2.2.1) ^^ (c.2.1 ^^ c.2.2.2))
    decide
  have hf : ∀ c, t false c = inst2 () c := fun _ => rfl
  have ht : ∀ c, t true c = (c.1 ^^ c.2.1, false) := fun _ => rfl
  have e2 : answers R2 = pairs (seen fun c : Case2 => c.1 ^^ c.2.1) :=
    (congrArg answers (funext₂ fun c p => propext eq_comm)).trans (answers_function _)
  have eQ : answers Q = pairs (seen fun c : Case2 => c ∈ H) :=
    (congrArg answers (funext₂ fun c p => propext ⟨fun h => propext h.symm, fun h => (iff_of_eq h).symm⟩)).trans
      (answers_function _)
  refine ⟨?_, ?_, ?_, ?_, hH⟩
  · rw [can_eq, e2]
    refine can_succ.2 (.inr ⟨false, rfl, fun o => can_zero.2 (met_pairs.2 ?_)⟩)
    rintro x ⟨hx, a⟩ y ⟨hy, b⟩ d
    exact d (show (x.1 ^^ x.2.1) = (y.1 ^^ y.2.1) by rw [(hH x).1 hx, (hH y).1 hy, ← hf, ← hf, a, b])
  · refine Set.eq_univ_of_forall fun p => ⟨(p.1, p.2, false, false), rfl, ?_⟩
    simp [inst2]
  · intro n h
    rw [can_eq, eQ] at h
    have h0 : ∅ ∉ pairs (seen fun c : Case2 => c ∈ H) := fun ⟨_, h, _⟩ => h
    have := (unbounded_iff h0 {false} Set.univ).1 ⟨n, by rwa [Finset.coe_singleton]⟩
      {(false, false, false, false), (true, false, true, false)} (Set.subset_univ _) ⟨_, .inl rfl⟩ ?_
    · refine this ⟨_, .inl rfl, _, .inr rfl, fun k => ?_⟩
      have k : (false = false) = (true = false) := k
      simp at k
    · rintro i hi ⟨x, hx, y, hy, d⟩
      obtain rfl : i = false := by simpa using hi
      rw [hf, hf] at d
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact d rfl
  · rw [can_eq, eQ]
    refine can_succ.2 (.inr ⟨true, trivial, fun o => can_succ.2 (.inr ⟨false, trivial, fun o' => can_zero.2 (met_pairs.2 ?_)⟩)⟩)
    rintro x ⟨⟨-, a⟩, b⟩ y ⟨⟨-, a'⟩, b'⟩ d
    have h1 : (x.1 ^^ x.2.1) = (y.1 ^^ y.2.1) := congrArg Prod.fst ((ht x).symm.trans (a.trans (a'.symm.trans (ht y))))
    have h2 : inst2 () x = inst2 () y := (hf x).symm.trans (b.trans (b'.symm.trans (hf y)))
    exact d (propext (show x ∈ H ↔ y ∈ H by rw [hH x, hH y, h1, h2]))

end RivalCompare
