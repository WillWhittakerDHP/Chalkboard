import B5Rounds
import B5Acting
import B5Cube
import CascadeMemory.Choice.Transversal.RecordSubfamilies
import CascadeMemory.Choice.Transversal.SufficiencyQueries
import CascadeMemory.Choice.Transversal.QuestionTrees
import CascadeMemory.Choice.Transversal.Covers
import CascadeMemory.Choice.Describability.AgreeSets
import CascadeMemory.Choice.Describability.AllowanceThreshold
import CascadeMemory.Choice.Describability.Obstructions
import CascadeMemory.Family.Hull.ResponseSets
import CascadeMemory.Family.Hull.Limits.Restriction
import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Inquiry.Issues.PartitionDecomposition
import CascadeMemory.Inquiry.Issues.ResidualPairs
import CascadeMemory.Inquiry.RestrictionFutures.Limits.AddedSituation
import CascadeMemory.Inquiry.Schema.RelationalContext
import CascadeMemory.Inquiry.Schema.Silence
import CascadeMemory.Organization.Occupancy.LosingLinks
import CascadeMemory.Settling.Obstructions.ChangingAccess
import CascadeMemory.Settling.Remedies.RecurringTests
import CascadeMemory.Settling.Remedies.SuppliedHypotheses
import CascadeMemory.Settling.Strategies.Residue
import CascadeMemory.State.Observation.ForgettingWords
import CascadeMemory.Support.Resolution.ObstructionCatalogue

/-!
# The sample, from the general lemmas

`type_of% @name` is the statement of the original, taken from the original itself, so there is no transcription; the
proofs use the original definitions, the three theory files and Mathlib.  Adapters come first.
-/

namespace B5.Compare
open _root_.Inquiry.Resolution
open Cascade Cascade.Inquiry.Schema.Bridge

/-! ## Adapters -/

section adapters
variable {W A B C O X Y ι E : Type}

theorem allResolve_iff {Adm : W → Prop} {P : W → O → Prop} {ans : W → A} : Rel.AllResolve Adm P ans ↔
    ∀ x, Adm x → ∀ y, Adm y → (∃ o, P x o ∧ P y o) → ans x = ans y :=
  ⟨fun h x hx y hy ⟨o, h1, h2⟩ => h o _ _ ⟨x, hx, rfl, h1⟩ ⟨y, hy, rfl, h2⟩, by
    rintro h o _ _ ⟨x, hx, rfl, h1⟩ ⟨y, hy, rfl, h2⟩; exact h x hx y hy ⟨o, h1, h2⟩⟩

theorem sufficient_iff [Nonempty A] {q : X → A} {t : ι → X → O} {J : Set ι} {Γ : Set X} :
    Choice.Transversal.Sufficient (partIssue q) t J Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y :=
  forall_shared_joint_iff

theorem isObstruction_iff {I : Issue W} {S : Set W} :
    Inquiry.Issues.MentionSome.IsObstruction I S ↔ Minimal (· ∉ I) S := by
  rw [Set.minimal_iff_forall_ssubset]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => not_not.symm

theorem excludes_iff {P : Type} {base : Set W} {prem : P → W → Prop} {S : Set P} :
    Support.Excludes base prem (fun _ => ()) Set.univ S ↔ ∀ m ∈ base, ∃ p ∈ S, ¬ prem p m := by
  simp [Support.Excludes, Support.fam]

theorem settleable_iff {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} :
    Settling.Settleable R t A n Γ ↔ Settled R t A n Γ := by
  induction n generalizing Γ with
  | zero =>
    refine ⟨?_, fun ⟨y, hy⟩ => ⟨.done y, trivial, hy⟩⟩
    rintro ⟨_ | _, hw, hs⟩
    exacts [⟨_, hs⟩, hw.elim]
  | succ n ih =>
    constructor
    · rintro ⟨_ | ⟨i, k⟩, hw, hs⟩
      exacts [.inl ⟨_, hs⟩, .inr ⟨i, hw.1, fun o => ih.1 ⟨k o, hw.2 o, hs o⟩⟩]
    · rintro (⟨y, hy⟩ | ⟨i, hi, h⟩)
      · exact ⟨.done y, trivial, hy⟩
      · choose σ hσ using fun o => ih.2 (h o)
        exact ⟨.ask i σ, ⟨hi, fun o => (hσ o).1⟩, fun o => (hσ o).2⟩

theorem settleableFrom_iff {Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q}
    {q : Q} {n : ℕ} {Γ : Set X} : Settling.Remedies.SettleableFrom R t acc next q n Γ ↔
      Win (fun s : Q × Set X => Shared R s.2) (fun s => acc s.1) (fun s i o => (next s.1 i o, cell t s.2 i o)) n
        (q, Γ) := by
  induction n generalizing Γ q with
  | zero =>
    refine ⟨?_, fun ⟨y, hy⟩ => ⟨.done y, trivial, hy⟩⟩
    rintro ⟨_ | _, hw, hs⟩
    exacts [⟨_, hs⟩, hw.elim]
  | succ n ih =>
    constructor
    · rintro ⟨_ | ⟨i, k⟩, hw, hs⟩
      exacts [.inl ⟨_, hs⟩, .inr ⟨i, hw.1, fun o => ih.1 ⟨k o, hw.2 o, hs o⟩⟩]
    · rintro (⟨y, hy⟩ | ⟨i, hi, h⟩)
      · exact ⟨.done y, trivial, hy⟩
      · choose σ hσ using fun o => ih.2 (h o)
        exact ⟨.ask i σ, ⟨hi, fun o => (hσ o).1⟩, fun o => (hσ o).2⟩

/-! The definitions of the sample against those of the theory. -/

theorem after_eq (eff : E → X → X) (w : List E) (x : X) :
    Inquiry.DisturbingTests.AdaptivePlans.after eff w x = B5.run eff w x := rfl

theorem mem_mentionSome {R : X → Y → Prop} {S : Set X} : S ∈ mentionSome R ↔ Shared R S := Iff.rfl

theorem mem_partIssue {q : X → A} {S : Set X} : S ∈ partIssue q ↔ Shared (fun x a => q x = a) S := Iff.rfl

theorem resolves_iff_factorsThrough {o : W → O} {q : W → A} {Γ : Set W} :
    Observation.Resolves Γ o q ↔ Function.FactorsThrough (Γ.domRestrict q) (Γ.domRestrict o) :=
  ⟨fun h x y e => h x x.2 y y.2 e, fun h x hx y hy e => @h ⟨x, hx⟩ ⟨y, hy⟩ e⟩

end adapters

/-! ## One answer everywhere, cells, relations -/

theorem lasting_partIssue : type_of% @Inquiry.DisturbingTests.AdaptivePlans.lasting_partIssue := by
  intro X E eff A f
  ext S
  exact (forall_congr' fun w => exists_congr fun a => Set.forall_mem_image).trans shared_pi_iff.symm

theorem mentionSome_graph : type_of% @Inquiry.Issues.MentionSome.mentionSome_graph := fun _ => rfl

theorem mentionSome_down : type_of% @Inquiry.Issues.MentionSome.mentionSome_down := fun _ _ _ h hs => Shared.mono hs h

theorem resolves_iff_cells_partIssue : type_of% @Inquiry.Issues.MentionSome.resolves_iff_cells_partIssue := by
  intro W A O _ q o Γ
  refine Iff.trans ?_ (forall_shared_cells_iff (K := fun x c => o x = c)).symm
  simp [Observation.Resolves, eq_comm]

theorem allResolve_iff_partIssue : type_of% @Rel.allResolve_iff_partIssue := by
  intro W O A Adm P ans _
  exact allResolve_iff.trans (forall_shared_cells_iff (Γ := {w | Adm w})).symm

theorem allResolve_iff_resolves_of_exact : type_of% @Rel.allResolve_iff_resolves_of_exact := by
  intro W O A Adm P ans obs h1 h2
  rw [allResolve_iff]
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => imp_congr_left ⟨?_, fun h => ⟨_, h1 x hx, h ▸ h1 y hy⟩⟩
  rintro ⟨o, ho, ho'⟩
  exact (h2 x hx o ho).symm.trans (h2 y hy o ho')

theorem allResolve_withSilence_iff : type_of% @Rel.allResolve_withSilence_iff := by
  intro W O A Adm P ans
  simp only [allResolve_iff, Observation.Resolves, Rel.withSilence, Option.exists, Option.elim, Set.mem_ofPred_eq]
  grind

theorem resolves_iff_inqImp : type_of% @Inquiry.Issues.PartitionDecomposition.resolves_iff_inqImp := by
  intro W A O _ q o Γ
  rw [resolves_iff_cells_partIssue]
  exact ⟨fun h T hT ⟨c, hc⟩ => Shared.mono (h c) fun x hx => ⟨hT hx, hc x hx⟩,
    fun h c => h _ Set.inter_subset_left ⟨c, fun x hx => hx.2⟩⟩

theorem no_confused_iff_cells : type_of% @Inquiry.Issues.ResidualPairs.no_confused_iff_cells := by
  intro M A B _ Γ s q
  rw [← resolves_iff_cells_partIssue]
  simp only [Family.Expansion.Refinement.Confused, Observation.Resolves]
  grind

theorem allResolve_iff_resolves_pair : type_of% @Residual.allResolve_iff_resolves_pair := by
  intro M B C A Γ s q o hs
  simp only [allResolve_iff, Observation.Resolves, Prod.mk.injEq] at *
  grind

theorem resolves_pair_iff_allResolve_cells : type_of% @Residual.resolves_pair_iff_allResolve_cells := by
  intro M B C A Γ s q o
  simp only [allResolve_iff, Observation.Resolves, Prod.mk.injEq]
  exact ⟨fun h b x hx y hy ⟨c, h1, h2⟩ => h x hx.1 y hy.1 ⟨hx.2.trans hy.2.symm, h1.trans h2.symm⟩,
    fun h x hx y hy e => h (s x) x ⟨hx, rfl⟩ y ⟨hy, e.1.symm⟩ ⟨o y, e.2, rfl⟩⟩

theorem needed_iff_cells : type_of% @Residual.needed_iff_cells := by
  intro M B C A Γ s q o
  rw [Residual.Needed, resolves_pair_iff_allResolve_cells, and_comm]
  rw [← not_forall]
  exact and_congr_right fun _ => not_congr ⟨fun h b x hx y hy => h x hx.1 y hy.1,
    fun h x hx y hy e => h (s x) x ⟨hx, rfl⟩ y ⟨hy, e.symm⟩ e⟩

theorem rneeded_graph_iff : type_of% @Residual.rneeded_graph_iff := by
  intro M B C A Γ s q o
  refine and_congr_right fun _ => ?_
  simp only [allResolve_iff, Observation.Resolves, Prod.mk.injEq, Residual.beside, Prod.exists]
  grind

theorem insert_criterion_needs_new :
    type_of% @Inquiry.RestrictionFutures.Limits.AddedSituation.insert_criterion_needs_new := by
  refine ⟨by simp [Withdrawal.SameFuture], fun h => ?_⟩
  have := (h {false} (Set.subset_univ _)).1 (shared_singleton.2 ⟨false, rfl⟩)
  simpa using shared_eq_iff.1 this true (by simp) false (by simp)

theorem hull_does_not_update : type_of% @Family.Hull.Limits.Restriction.hull_does_not_update := by
  have hF : ({{false}, {true}} : Set (Set Bool)) \ {{true}} = {{false}} := by
    ext S
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, h ▸ by simp⟩⟩
  have h0 : (∅ : Set Bool) ∈ ({∅, {false}, {true}} : Set (Set Bool)) \ {{true}} :=
    ⟨by simp, (Set.singleton_ne_empty true).symm⟩
  refine ⟨{{false}, {true}}, {∅, {false}, {true}}, ?_, hF ▸ ⟨false, by simp⟩, fun ⟨a, ha⟩ => ha ∅ h0, fun h => ?_⟩
  · refine Prod.ext (Set.ext fun b => ?_) (Set.ext fun b => ?_) <;> cases b <;> simp [Family.hull]
  · have e : ⋂₀ (({{false}, {true}} : Set (Set Bool)) \ {{true}}) = ⋂₀ ({∅, {false}, {true}} \ {{true}}) :=
      congrArg Prod.fst h
    exact (hF ▸ e).subset (by simp : false ∈ ⋂₀ ({{false}} : Set (Set Bool))) ∅ h0

theorem restrictions_decided_iff : type_of% @Family.Hull.ResponseSets.restrictions_decided_iff := by
  intro M A R Γ
  constructor
  · intro h
    by_contra! hc
    obtain ⟨hU, a, m, hm, hma⟩ := hc
    exact Set.not_nonempty_empty (hU ▸ (h {m} (by simpa) (by simp)).1 (shared_singleton.2 ⟨a, hma⟩))
  · rintro (hU | hP) Δ hΔ ⟨m, hm⟩
    · exact iff_of_true (Shared.mono (S := Γ) hU hΔ) hU
    · have no (b) : ¬ R m b := fun hb => (hP ▸ (⟨m, hΔ hm, hb⟩ : b ∈ _root_.Organization.Incidence.exImg R Γ) : b ∈ (∅ : Set A))
      exact iff_of_false (fun ⟨b, hb⟩ => no b (hb m hm)) fun ⟨b, hb⟩ => no b (hb (hΔ hm))

theorem allBut_kWitnessed_iff : type_of% @Inquiry.Issues.ObstructionBreaking.allBut_kWitnessed_iff := by
  intro n k
  have key (S : Set (Fin n)) : S ∈ mentionSome (Inquiry.Issues.ObstructionBreaking.AllBut (W := Fin n)) ↔ S ≠ Set.univ :=
    shared_ne_iff
  simp only [Inquiry.Issues.ObstructionBreaking.KWitnessed, key]
  constructor
  · intro h
    by_contra hk
    refine h Set.univ (fun T _ hT e => ?_) rfl
    rw [e, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hT
    exact hk (by exact_mod_cast hT)
  · rintro h Γ hΓ rfl
    exact hΓ Set.univ subset_rfl (by simpa [Set.encard_univ] using h) rfl

/-! ## Obstructions -/

theorem graph_obsBase_iff : type_of% @Support.Resolution.ObstructionCatalogue.graph_obsBase_iff := by
  intro M B _ q base O
  refine (and_congr_right fun _ => isObstruction_iff.trans minimal_not_shared_eq_iff).trans ?_
  constructor
  · rintro ⟨h, x, y, hq, rfl⟩
    exact ⟨x, y, h (by simp), h (by simp), hq, rfl⟩
  · rintro ⟨x, y, hx, hy, hq, rfl⟩
    exact ⟨Set.pair_subset hx hy, x, y, hq, rfl⟩

theorem mem_iff_hits {M P : Type} {I : Issue M} {base : Set M} {prem : P → M → Prop}
    (hI : ∀ S T : Set M, T ⊆ S → S ∈ I → T ∈ I) (hc : Inquiry.RestrictionFutures.ObsComplete I base) {S : Set P} :
    Support.fam base prem S ∈ I ↔
      ∀ O ∈ Inquiry.RestrictionFutures.Obs I base, ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
  constructor
  · intro h O hO
    by_contra! hn
    exact hO.2.1 (hI (Support.fam base prem S) O (fun m hm => ⟨hO.1 hm, hn m hm⟩) h)
  · intro h
    by_contra hn
    obtain ⟨O, hO, hO'⟩ := hc (Support.fam base prem S) (fun _ hm => hm.1) hn
    obtain ⟨m, hm, p, hp, hpm⟩ := h O ⟨hO.trans fun _ hm => hm.1, hO'⟩
    exact hpm ((hO hm).2 p hp)

theorem resolves_iff_hits : type_of% @Support.Resolution.ObstructionCatalogue.resolves_iff_hits := by
  intro M A P R base prem hc S
  exact (mem_iff_hits (mentionSome_down R) hc).trans ⟨fun h O h1 h2 => h O ⟨h1, h2⟩, fun h O hO => h O hO.1 hO.2⟩

theorem perResponse_eq_obstruction : type_of% @Support.Resolution.ObstructionCatalogue.perResponse_eq_obstruction := by
  intro M A P R base prem hc C
  ext S
  refine and_congr_right fun hS => ?_
  have hv (m : M) : (S ∩ Support.Transversals.viol prem C m).Nonempty ↔ ∃ p ∈ S, ¬ prem p m :=
    exists_congr fun p => and_congr_right fun hp => and_iff_right (hS hp)
  have hU (O : Set M) : (S ∩ ⋃ m ∈ O, Support.Transversals.viol prem C m).Nonempty ↔ ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
    simp only [Set.inter_iUnion₂, Set.nonempty_iUnion, hv, exists_prop]
  simp only [hv, hU]
  rw [← mem_iff_hits (mentionSome_down R) hc]
  refine exists_congr fun a => forall_congr' fun m => ?_
  change _ ↔ (m ∈ base ∧ _) → _
  grind

theorem graph_obsExcludes_iff : type_of% @Support.Resolution.ObstructionCatalogue.graph_obsExcludes_iff := by
  intro M B P _ q base prem S
  rw [excludes_iff]
  simp only [graph_obsBase_iff, Support.Resolution.ObstructionCatalogue.obsPrem, Support.fam, Set.mem_ofPred_eq]
  constructor
  · rintro h x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    by_contra hq
    obtain ⟨p, hp, hn⟩ := h _ ⟨x, y, hx, hy, hq, rfl⟩
    exact hn (by rintro _ (rfl | rfl); exacts [hx' p hp, hy' p hp])
  · rintro h _ ⟨x, y, hx, hy, hq, rfl⟩
    by_contra! hn
    exact hq (h x ⟨hx, fun p hp => hn p hp x (by simp)⟩ y ⟨hy, fun p hp => hn p hp y (by simp)⟩)

theorem graph_obs_eq_pair : type_of% @Support.Resolution.ObstructionCatalogue.graph_obs_eq_pair := by
  intro M B P _ q base prem S
  have h1 : Support.Excludes (Inquiry.RestrictionFutures.Delta q base)
      (Support.Resolution.ObstructionCatalogue.pairPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ Support.fam base prem S, ∀ y ∈ Support.fam base prem S, q x = q y := by
    rw [excludes_iff]
    simp only [Inquiry.RestrictionFutures.Delta, Support.Resolution.ObstructionCatalogue.pairPrem, Support.fam,
      Set.mem_ofPred_eq, Prod.forall]
    grind
  exact ⟨(graph_obsExcludes_iff ..).trans h1.symm, h1.trans shared_eq_iff.symm⟩

theorem pExcludes_iff_forall_obs : type_of% @Support.Resolution.Examples.PairObstructions.pExcludes_iff_forall_obs := by
  intro ι β γ D f J
  have h1 : Support.Excludes (Inquiry.RestrictionFutures.Delta f D) Support.Relevance.pairPrem (fun _ => ())
      Set.univ J ↔ ∀ x ∈ D, ∀ y ∈ D, (∀ i ∈ J, x i = y i) → f x = f y := by
    rw [excludes_iff]
    simp only [Inquiry.RestrictionFutures.Delta, Support.Relevance.pairPrem, Set.mem_ofPred_eq, Prod.forall]
    grind
  rw [h1]
  refine ⟨fun h c hc => ?_, fun h x hx y hy hJ => ?_⟩
  · have : Nonempty γ := ⟨f c⟩
    exact (graph_obsExcludes_iff ..).2 fun x hx y hy =>
      h x hx.1 y hy.1 fun i hi => (hx.2 i hi).trans (hy.2 i hi).symm
  · have : Nonempty γ := ⟨f x⟩
    exact (graph_obsExcludes_iff ..).1 (h x hx) x ⟨hx, fun _ _ => rfl⟩ y ⟨hy, fun i hi => (hJ i hi).symm⟩

/-! ## Families of tests -/

open Choice.Transversal in
theorem sufficient_partIssue_iff : type_of% @sufficient_partIssue_iff := fun _ => sufficient_iff

theorem maximal_insufficient_eq_agree : type_of% @Choice.Describability.maximal_insufficient_eq_agree := by
  intro X ι O t Γ A q M hM
  obtain ⟨z, -⟩ : ∃ z ∈ Γ, Choice.Transversal.jointCell t M Γ z ∉ partIssue q := by
    simpa [Choice.Transversal.Sufficient] using hM.1
  have : Nonempty A := ⟨q z⟩
  simp only [Set.mem_ofPred_eq, sufficient_iff] at hM
  have hn := hM.1
  push Not at hn
  obtain ⟨x, hx, y, hy, hq, hag⟩ := hn
  refine ⟨x, hx, y, hy, hq, hM.eq_of_subset (fun h => ?_) hag⟩
  obtain ⟨i, hi, hne⟩ := h x hx y hy hq
  exact hne hi

theorem onlyTogether_not_describable : type_of% @Choice.Describability.onlyTogether_not_describable := by
  have hs (J : Set Bool) : Choice.Transversal.Sufficient (partIssue id) Choice.Describability.onlyTogether {J} Set.univ ↔
      ∀ i, i ∈ J := by
    rw [sufficient_iff]
    by_cases hJ : ∀ i, i ∈ J <;> simp [Choice.Describability.onlyTogether, hJ, -Bool.forall_bool]
  refine ⟨fun J K hJK x y => ?_, hs, fun ⟨E, _, hE⟩ => ?_⟩
  · by_cases hJ : ∀ i, i ∈ J
    · simp only [Choice.Describability.onlyTogether, hJ, fun i => hJK (hJ i)]; exact id
    · simp only [Choice.Describability.onlyTogether, hJ, ite_false, implies_true]
  · refine (hs ∅).1 ((hE ∅).2 fun S hS => ?_) true
    obtain ⟨i, -, x, -, y, -, hne⟩ := (hE Set.univ).1 ((hs _).2 fun _ => trivial) S hS
    have : ¬ ∀ j, j ∈ ({i} : Set Bool) := fun h => by simpa using h (!i)
    exact absurd (by simp only [Choice.Transversal.ExactConverses.single, Choice.Describability.onlyTogether, this,
      ite_false]) hne

theorem isUpperSet_iff_exists_sufficient_tests :
    type_of% @Choice.Transversal.isUpperSet_iff_exists_sufficient_tests := by
  intro ι F
  constructor
  · intro hF
    obtain ⟨t, ht⟩ := exists_separates_of_isUpperSet hF
    refine ⟨_, _, Prod.snd, t, Set.ext fun B => (ht B).trans ?_⟩
    simp [sufficient_iff]
  · rintro ⟨X, O, q, t, rfl⟩ B B' h hB
    rw [Set.mem_ofPred_eq, sufficient_iff] at *
    exact fun x hx y hy hq => (hB x hx y hy hq).imp fun i hi => ⟨h hi.1, hi.2⟩

theorem isUpperSet_iff_exists_sufficient : type_of% @Choice.Transversal.isUpperSet_iff_exists_sufficient := by
  intro ι F
  refine isUpperSet_iff_exists_sufficient_tests.trans ⟨?_, ?_⟩
  · rintro ⟨X, O, q, t, rfl⟩
    refine ⟨X, Option O, q, fun i x => i.map fun i => t i x, Set.ext fun B => ?_⟩
    simp [sufficient_iff]
  · rintro ⟨X, O, q, t, rfl⟩
    refine isUpperSet_iff_exists_sufficient_tests.1 fun B B' h hB => ?_
    rw [Set.mem_ofPred_eq, sufficient_iff] at *
    exact fun x hx y hy hq => (hB x hx y hy hq).imp fun i hi =>
      ⟨Set.union_subset_union_right _ (Set.image_mono h) hi.1, hi.2⟩

theorem mem_separated {X O : Type} {f : X → O} {x y : X} :
    s(x, y) ∈ Choice.Transversal.separatedPairs f ↔ f x ≠ f y := by simp [Choice.Transversal.separatedPairs]

theorem sufficient_iff_confusedPairs : type_of% @Choice.Transversal.sufficient_iff_confusedPairs := by
  intro X A ι O _ q t J Γ
  classical
  have mem (x y : X) : s(x, y) ∈ Choice.Transversal.confusedPairs q Γ ↔ (x ∈ Γ ∧ y ∈ Γ) ∧ q x ≠ q y := by
    refine Finset.mem_filter.trans ?_
    rw [Finset.mk_mem_sym2_iff, mem_separated]
  rw [sufficient_iff]
  refine ⟨fun h z => ?_, fun h x hx y hy hq => ?_⟩
  · induction z with | _ x y =>
    simpa only [mem, mem_separated] using fun hz => h x hz.1.1 y hz.1.2 hz.2
  · simpa only [mem_separated] using h s(x, y) ((mem x y).2 ⟨⟨hx, hy⟩, hq⟩)

theorem sufficient_isNone_iff_cover : type_of% @Choice.Transversal.sufficient_isNone_iff_cover := by
  intro U ι S B
  rw [sufficient_iff]
  constructor
  · intro h u
    simpa using h none trivial (some u) trivial (by simp)
  · rintro h (_ | x) - (_ | y) - hq <;> simp_all

noncomputable instance {ι α : Type} (S : ι → Set α) (i : ι) : DecidablePred (· ∈ S i) := fun _ => Classical.propDecidable _

theorem greedy_iff {α ι : Type} {S : ι → Set α} {l : List ι} {P : Finset α} :
    Choice.Transversal.Greedy S P l ↔ B5.Greedy S P l := by
  induction l generalizing P with
  | nil => exact Iff.rfl
  | cons i l ih => exact and_congr Iff.rfl (and_congr Iff.rfl ih)

theorem exists_sufficient_append : type_of% @Choice.Transversal.Greedy.exists_sufficient_append := by
  intro X A ι O _ q t Γ l hl J hJ
  obtain ⟨l', hg, hc⟩ := (greedy_iff.1 hl).exists_append fun z hz =>
    ((sufficient_iff_confusedPairs q t J Γ).1 hJ z hz).imp fun _ h => h.2
  exact ⟨l', greedy_iff.2 hg, (sufficient_iff_confusedPairs q t _ Γ).2 hc⟩

theorem length_le_of_sufficient : type_of% @Choice.Transversal.Greedy.length_le_of_sufficient := by
  intro X A ι O _ q t Γ l hl B hB
  exact (greedy_iff.1 hl).length_le ((sufficient_iff_confusedPairs q t B Γ).1 hB)

/-! ## Rounds of undisturbed tests -/

theorem settleableOn_of_recurs : type_of% @Settling.Remedies.settleableOn_of_recurs := by
  intro X Y ι O R t T U n Γ W m hT hU hm h
  exact settleableFrom_iff.2 (Settled.dated hT hU hm (settleable_iff.1 h))

theorem exists_report_zero_iff_cover : type_of% @Choice.Transversal.exists_report_zero_iff_cover := by
  intro X Y ι O _ R t A Γ k
  classical
  constructor
  · rintro ⟨β, f, hf, hk⟩
    choose y hy using fun b => show Shared R _ from settleable_iff.1 (hf b)
    exact ⟨y '' (f '' Γ), (Set.encard_image_le _ _).trans hk,
      fun x hx => ⟨y (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, hy (f x) x ⟨hx, rfl⟩⟩⟩
  · rintro ⟨S, hk, hS⟩
    choose! y hyS hy using hS
    refine ⟨Y, y, fun b => settleable_iff.2 ⟨b, ?_⟩, (Set.encard_le_encard ?_).trans hk⟩
    · rintro x ⟨hx, rfl⟩; exact hy x hx
    · rintro _ ⟨x, hx, rfl⟩; exact hyS x hx

theorem shared_orAmong {X Y : Type} {R : X → Y → Prop} {k : ℕ∞} {S : Set X} :
    Shared (Settling.orAmong R k) S ↔ Shared R S ∨ S.encard ≤ k := by
  constructor
  · rintro ⟨y | C, h⟩
    · exact .inl ⟨y, h⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · exact .inr ((Set.encard_le_encard fun z hz => (h z hz).1).trans (h x hx).2)
  · rintro (⟨y, h⟩ | h)
    exacts [⟨.inl y, h⟩, ⟨.inr S, fun x hx => ⟨hx, h⟩⟩]

theorem residue_le_iff : type_of% @Settling.residue_le_iff := by
  intro X Y ι O R t A n Γ k
  have hne : {k | Settling.Settleable (Settling.orAmong R k) t A n Γ}.Nonempty :=
    ⟨⊤, settleable_iff.2 (Win.mono (n := 0) (Nat.zero_le _) (shared_orAmong.2 (.inr le_top)))⟩
  refine ⟨fun h => settleable_iff.2 (Settled.mono (fun S hS => ?_) subset_rfl le_rfl subset_rfl
    (settleable_iff.1 (csInf_mem hne))), fun h => sInf_le h⟩
  exact shared_orAmong.2 ((shared_orAmong.1 hS).imp_right fun hk => hk.trans h)

theorem residue_eq_zero_iff : type_of% @Settling.residue_eq_zero_iff := by
  intro X Y ι O R t A n Γ _
  rw [← nonpos_iff_eq_zero, residue_le_iff, settleable_iff, settleable_iff]
  refine ⟨Settled.mono (fun S hS => ?_) subset_rfl le_rfl subset_rfl,
    Settled.mono (fun S hS => shared_orAmong.2 (.inl hS)) subset_rfl le_rfl subset_rfl⟩
  refine (shared_orAmong.1 hS).elim id fun h => ?_
  obtain rfl := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 h)
  exact shared_empty

theorem settleable_iff_no_obstruction : type_of% @Settling.settleable_iff_no_obstruction := by
  intro X Y ι O _ R t A Γ
  exact ⟨fun ⟨_, h⟩ Δ hΔ hne ha => (settleable_iff.1 h).shared_of_agree hΔ hne ha,
    fun h => ⟨_, settleable_iff.2 ((settled_card_iff le_rfl).2 h)⟩⟩

theorem forall_not_settleableFrom_iff : type_of% @Settling.Obstructions.forall_not_settleableFrom_iff := by
  intro X Y ι O Q R t acc next q Γ h
  simp only [settleableFrom_iff, ← not_exists]
  refine Iff.trans (not_congr ?_) not_wins_iff
  rcases isEmpty_or_nonempty Y with hY | hY
  · rcases isEmpty_or_nonempty O with hO | ⟨⟨o⟩⟩
    · exact (wins_iff_exists_win fun _ _ _ => ⟨∅, Set.finite_empty, fun o => isEmptyElim o⟩).symm
    · refine ⟨fun ⟨_, h⟩ => h.wins, fun h => False.elim ?_⟩
      generalize (q, Γ) = s at h
      induction h with
      | stop h => exact isEmptyElim h.choose
      | ask i _ _ ih => exact ih o
  · refine (wins_iff_exists_win fun s i hi => ⟨_, h _ i hi, fun o ho => ?_⟩).symm
    exact shared_empty.mono fun x hx => ho ⟨x, hx.2⟩

theorem shared_polarity : type_of% @Settling.Remedies.Examples.SharedVersusSeparateTests.shared_polarity := by
  intro H t Q
  have key : ∀ c, c ∈ H ↔ (c.1 ^^ c.2.1) =
      ((Settling.Remedies.Examples.SharedVersusSeparateTests.inst2 () c).1 ^^
        (Settling.Remedies.Examples.SharedVersusSeparateTests.inst2 () c).2) := by
    simp only [H, Set.mem_ofPred_eq]; decide
  refine ⟨⟨.ask false fun o => .done (xor o.1 o.2), ⟨rfl, fun _ => trivial⟩, ?_⟩, ?_, fun n h => ?_,
    ⟨.ask false fun o => .ask true fun p => .done (p.1 = xor o.1 o.2),
      ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩, key⟩
  · rintro o c ⟨hc, rfl⟩
    exact ((key c).1 hc).symm
  · exact Set.eq_univ_of_forall fun o =>
      ⟨(o.1, o.2, false, false), rfl, by simp [Settling.Remedies.Examples.SharedVersusSeparateTests.inst2]⟩
  · obtain ⟨p, hp⟩ := (settleable_iff.1 h).shared_of_agree
      (Δ := {(false, false, false, false), (false, true, false, true)}) (Set.subset_univ _) (Set.insert_nonempty ..)
      (by rintro _ rfl x (rfl | rfl) y (rfl | rfl) <;> rfl)
    have h1 := hp _ (.inl rfl)
    have h2 := hp _ (.inr rfl)
    simp [Q, H] at h1 h2
    exact h2 h1
  · rintro o p c ⟨⟨-, rfl⟩, rfl⟩
    exact (key c).symm

theorem settleable_iff_exists_splitOnRoute :
    type_of% @Choice.Transversal.Allowance.settleable_iff_exists_splitOnRoute := by
  intro X Y ι O _ R t A n Γ
  constructor
  · rintro ⟨σ, hw, hs⟩
    refine ⟨Choice.Transversal.Allowance.shape σ, ?_, ?_⟩
    · clear hs
      induction σ generalizing n with
      | done => trivial
      | ask i k ih => cases n with
        | zero => exact hw
        | succ n => exact ⟨hw.1, fun o => ih o _ (hw.2 o)⟩
    · clear hw
      induction σ generalizing Γ with
      | done y => exact fun S hS _ hn => hn ⟨y, fun x hx => hs x (hS hx)⟩
      | ask i k ih => exact fun S hS hne hn => .inr fun o ho => ih o _ (hs o) S (fun x hx => ⟨hS hx, ho x hx⟩) hne hn
  · rintro ⟨τ, hw, hs⟩
    rw [settleable_iff]
    induction τ generalizing n Γ with
    | done =>
      refine Win.mono (n := 0) (Nat.zero_le _) ?_
      rcases Γ.eq_empty_or_nonempty with rfl | hne
      · exact shared_empty
      · exact not_not.1 fun hn => hs Γ subset_rfl hne hn
    | ask i k ih => cases n with
      | zero => exact hw.elim
      | succ n =>
        refine .inr ⟨i, hw.1, fun o => ih o _ _ (hw.2 o) fun S hS hne hn => ?_⟩
        obtain ⟨x, hx, y, hy, h⟩ | h := hs S (fun x hx => (hS hx).1) hne hn
        · exact absurd ((hS hx).2.trans (hS hy).2.symm) h
        · exact h o fun x hx => (hS hx).2

theorem not_settleable_indicators : type_of% @Choice.Describability.not_settleable_indicators := by
  intro X n S h hs
  rw [settleable_iff] at hs
  have key (T : Finset X) (hT : 1 < T.card) : ¬ Shared (Eq : X → X → Prop) T := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hT
    exact hab ((hy a ha).trans (hy b hb).symm)
  classical
  induction n generalizing S with
  | zero => exact key S h hs
  | succ n ih =>
    obtain h0 | ⟨_, ⟨a, rfl⟩, h1⟩ := hs
    · exact key S (by omega) h0
    · refine ih (S := S.erase a) (by have := Finset.pred_card_le_card_erase (s := S) (a := a); omega)
        (Settled.mono (fun _ => id) subset_rfl le_rfl (fun x hx => ?_) (h1 false))
      simpa [cell, and_comm] using hx

theorem settleable_one_iff : type_of% @Choice.Describability.Examples.DuplicatedCase.settleable_one_iff := by
  intro J
  constructor
  · intro h
    by_contra hJ
    obtain ⟨y, hy⟩ | ⟨i, hi, hc⟩ := settleable_iff.1 h
    · exact absurd ((hy 0 trivial).trans (hy 1 trivial).symm) (by decide)
    · obtain ⟨y, hy⟩ := hc 0
      have h2 := hy 2
      fin_cases i
      · exact absurd ((hy 1 ⟨trivial, by decide⟩).trans (hy 2 ⟨trivial, by decide⟩).symm) (by decide)
      · exact absurd ((hy 0 ⟨trivial, by decide⟩).trans (hy 2 ⟨trivial, by decide⟩).symm) (by decide)
      · exact hJ hi
  · intro h
    refine ⟨.ask 2 fun o => .done (Choice.Describability.Examples.DuplicatedCase.c o), ⟨h, fun _ => trivial⟩, ?_⟩
    rintro o x ⟨-, rfl⟩
    rfl

/-! ## Marginals -/

theorem sufficient_records_iff : type_of% @Choice.Transversal.sufficient_records_iff := by
  intro ι κ _ _ _ R Q J
  rw [sufficient_iff]
  have hP (w : (ι → Bool) → ℚ) : Records.Determination.Reliability.P w Q = ∑ ω, w ω * Records.Determination.qv Q ω := by
    simp [Records.Determination.Reliability.P, Records.Determination.qv]
  have hm (w : (ι → Bool) → ℚ) (j : κ) : Records.Determination.record w (R j) = marg w (R j) := by
    funext v
    simp only [Records.Determination.record, Records.Determination.recordLaw, LinearMap.pi_apply, LinearMap.sum_apply,
      marg]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change (if (fun i : R j => ω i) = v then _ else _ : ((ι → Bool) → ℚ) →ₗ[ℚ] ℚ) w = _
    split_ifs <;> rfl
  refine Iff.trans ?_ (marginals_fix_iff R (J : Set κ) (Records.Determination.qv Q))
  simp only [hP, hm, ne_eq, Sigma.mk.injEq, true_and, heq_eq_eq, Set.mem_ofPred_eq]
  refine ⟨fun h μ ν hμ hν hr => ?_, fun h μ hμ ν hν hne => ?_⟩
  · by_contra hc
    obtain ⟨j, hj, hne⟩ := h μ hμ ν hν hc
    exact hne (hr j hj)
  · by_contra! hc
    exact hne (h μ ν hμ hν hc)

/-! ## Tests that change the state -/

open Inquiry.DisturbingTests.AdaptivePlans

section acting
variable {X E Y A : Type} {M : Model X E Y} {F : Set X} {f : X → A} {x y : X}

theorem run_preset (w : List E) (x : X) : M.run (preset w) x = readings M.read M.effect w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg _ (ih _)

theorem asks_preset (w : List E) (x : X) : M.asks (preset w) x = w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg _ (ih _)

/-- If the tests made at `x` read the same at `y`, the strategy goes the same way. -/
theorem same_course {t : Tree E Y}
    (h : readings M.read M.effect (M.asks t x) x = readings M.read M.effect (M.asks t x) y) :
    M.run t x = M.run t y ∧ M.asks t x = M.asks t y := by
  induction t generalizing x y with
  | done => exact ⟨rfl, rfl⟩
  | ask e k ih =>
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have := ih _ h2
    simp only [Model.run, Model.asks]
    rw [← h1]
    exact ⟨congrArg _ this.1, congrArg _ this.2⟩

/-- A map of states that commutes with every test made at `x` commutes with the strategy there. -/
theorem course_map {j : X → X} {t : Tree E Y} (h : ∀ e ∈ M.asks t x, ∀ z, M.read e (j z) = M.read e z ∧
    M.effect e (j z) = j (M.effect e z)) : M.run t (j x) = M.run t x ∧ M.asks t (j x) = M.asks t x ∧
      M.final (M.asks t x) (j x) = j (M.final (M.asks t x) x) := by
  induction t generalizing x with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ask e k ih =>
    simp only [Model.asks, List.forall_mem_cons] at h
    obtain ⟨hr, he⟩ := h.1 x
    obtain ⟨h1, h2, h3⟩ := ih _ h.2
    simp only [Model.run, Model.asks, hr, he, h1, h2, true_and]
    exact (congrArg (M.final _) he).trans h3

theorem settlesPresent_iff {t : Tree E Y} : M.SettlesPresent F (partIssue f) t ↔ ∀ x ∈ F, ∀ y ∈ F,
    M.run t x = M.run t y → f (M.final (M.asks t x) x) = f (M.final (M.asks t y) y) := by
  have one (x : X) : M.presentCell F t x ∈ partIssue f ↔
      Shared (fun y a => f (M.final (M.asks t y) y) = a) {y | y ∈ F ∧ M.run t y = M.run t x} :=
    exists_congr fun a => Set.forall_mem_image
  refine (forall₂_congr fun x hx => (one x).trans (shared_eq_iff_of (.inl ⟨x, hx, rfl⟩))).trans ?_
  exact ⟨fun h x hx y hy hr => h x hx x ⟨hx, rfl⟩ y ⟨hy, hr.symm⟩,
    fun h _ _ x hx y hy => h x hx.1 y hy.1 (hx.2.trans hy.2.symm)⟩

/-- For what lasts, in the terms of the lists of tests. -/
theorem settles_lasting_preset_iff {w : List E} : M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) ↔
    ∀ x ∈ F, ∀ y ∈ F, readings M.read M.effect w x = readings M.read M.effect w y →
      ∀ u, f (B5.run M.effect u (B5.run M.effect w x)) = f (B5.run M.effect u (B5.run M.effect w y)) := by
  rw [lasting_partIssue, settlesPresent_iff]
  simp only [run_preset, asks_preset, funext_iff]
  rfl

theorem fut_iff : Withdrawal.Ledgers.EntryLedger.Fut (fun z e => M.effect e z) f Set.univ x y ↔
    ∀ u, f (B5.run M.effect u x) = f (B5.run M.effect u y) :=
  ⟨fun h u => h u fun _ _ => trivial, fun h u _ => h u⟩

/-- The bound of the original, `n ^ 4`, is `(n - 1) * n ^ 2` here. -/
theorem exists_lasting_cubic (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) y →
      Withdrawal.Ledgers.EntryLedger.Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v y)) :
    ∃ w : List E, w.length ≤ (F.ncard - 1) * F.ncard ^ 2 ∧
      M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) := by
  simp only [run_preset, fut_iff] at h
  simpa only [settles_lasting_preset_iff] using exists_list_cubic hF hcl h

/-- Settling the present by some strategy is winning from `F`, the position being the set of present states. -/
theorem exists_settlesPresent_iff_wins {I : Issue X} : (∃ t, M.SettlesPresent F I t) ↔
    Wins (fun S : Set X => S.Nonempty → S ∈ I) (fun _ => (Set.univ : Set E))
      (fun S e y => M.effect e '' {x | x ∈ S ∧ M.read e x = y}) F := by
  have done (F : Set X) (u : Unit) : M.SettlesPresent F I (.done u) ↔ (F.Nonempty → F ∈ I) := by
    have c (x : X) : M.presentCell F (.done u) x = F := by ext; simp [Model.presentCell, Model.run, Model.asks, Model.final, after]
    simp only [Model.SettlesPresent, c]
    exact ⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩
  have ask (F : Set X) (e : E) (k : Y → Tree E Y) : M.SettlesPresent F I (.ask e k) ↔
      ∀ y, M.SettlesPresent (M.effect e '' {x | x ∈ F ∧ M.read e x = y}) I (k y) := by
    have c (x : X) : M.presentCell F (.ask e k) x =
        M.presentCell (M.effect e '' {z | z ∈ F ∧ M.read e z = M.read e x}) (k (M.read e x)) (M.effect e x) := by
      ext z
      constructor
      · rintro ⟨x', ⟨hx', hr⟩, rfl⟩
        obtain ⟨h1, h2⟩ := List.cons.inj hr
        rw [h1] at h2
        exact ⟨_, ⟨⟨x', ⟨hx', h1⟩, rfl⟩, h2⟩, by simp only [Model.asks, h1]; rfl⟩
      · rintro ⟨_, ⟨⟨x', ⟨hx', h1⟩, rfl⟩, h2⟩, rfl⟩
        exact ⟨x', ⟨hx', by simp only [Model.run, h1]; exact congrArg _ h2⟩, by simp only [Model.asks, h1]; rfl⟩
    refine ⟨?_, fun h x hx => c x ▸ h _ _ ⟨x, ⟨hx, rfl⟩, rfl⟩⟩
    rintro h y _ ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact c x ▸ h x hx
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing F with
    | done u => exact .stop ((done F u).1 ht)
    | ask e k ih => exact .ask e trivial fun y => ih y ((ask F e k).1 ht y)
  · intro h
    induction h with
    | stop h => exact ⟨.done (), (done _ _).2 h⟩
    | ask e _ _ ih =>
      choose k hk using ih
      exact ⟨.ask e k, (ask _ e k).2 hk⟩

end acting

theorem mem_lasting_partIssue_iff : type_of% @Inquiry.DisturbingTests.AdaptivePlans.mem_lasting_partIssue_iff := by
  intro X E eff A f S hS
  rw [lasting_partIssue]
  refine (shared_eq_iff_of (.inl hS)).trans ?_
  simp only [funext_iff]
  exact forall₂_congr fun x _ => forall₂_congr fun y _ => (fut_iff (M := ⟨fun _ _ => (), eff⟩)).symm

theorem exists_lasting_partIssue_length_le : type_of% @Model.exists_lasting_partIssue_length_le := by
  intro X E Y M F A f hF hcl h
  obtain ⟨w, hl, hw⟩ := exists_lasting_cubic hF hcl h
  refine ⟨w, ?_, hw⟩
  rw [← hF.cast_ncard_eq]
  have : (F.ncard - 1) * F.ncard ^ 2 ≤ F.ncard * F.ncard * (F.ncard * F.ncard) := by
    rcases Nat.eq_zero_or_pos F.ncard with h | h
    · simp [h]
    · rw [pow_two]; exact Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.le_mul_of_pos_left _ h))
  exact_mod_cast hl.trans this

theorem exists_lasting_partIssue_iff_pairs : type_of% @Model.exists_lasting_partIssue_iff_pairs := by
  intro X E Y M F A f hF hcl
  refine ⟨fun ⟨t, ht⟩ x hx y hy => ⟨M.asks t x, fun hr => ?_⟩,
    fun h => (exists_lasting_cubic hF hcl h).imp' preset fun _ h => h.2⟩
  rw [lasting_partIssue, settlesPresent_iff] at ht
  rw [run_preset, run_preset] at hr
  have hc := same_course hr
  exact fut_iff.2 fun u => (congrFun (ht x hx y hy hc.1) u).trans (by rw [← hc.2])

theorem exists_forgetting_cubic {S A O : Type} [Finite S] (act : A → S → S) (f : S → O)
    (h : ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) :
    ∃ w : List A, w.length ≤ (Nat.card S - 1) * Nat.card S ^ 2 ∧
      ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  have hr (w : List A) (s s' : S) : readings (fun _ _ => ()) act w s = readings (fun _ _ => ()) act w s' :=
    List.ext_getElem (by simp [length_readings]) fun _ _ _ => rfl
  obtain ⟨w, hl, hw⟩ := exists_list_cubic (read := fun _ _ => ()) (eff := act) (f := f) Set.finite_univ
    (fun _ _ _ => trivial) fun s _ s' _ => (h s s').imp fun v hv _ u => by simpa only [after, run_append] using hv u
  exact ⟨w, by simpa [Set.ncard_univ] using hl, fun s s' u => by
    simpa only [after, run_append] using hw s trivial s' trivial (hr w s s') u⟩

theorem exists_forgetting_class_iff : type_of% @State.Observation.ResetWords.exists_forgetting_class_iff := by
  intro S A O _ act f
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := exists_forgetting_cubic act f h
  refine ⟨w, hl.trans ?_, hw⟩
  rcases Nat.eq_zero_or_pos (Nat.card S) with h | h
  · simp [h]
  · calc (Nat.card S - 1) * Nat.card S ^ 2 ≤ Nat.card S * Nat.card S ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ = Nat.card S ^ 3 := by ring
      _ ≤ Nat.card S ^ 4 := Nat.pow_le_pow_right h (by omega)

theorem not_preserved : type_of% @Covered.not_preserved := fun h => by
  have := shared_eq_iff.1 (h (some false) {x | x.1 = true ∧ x.2.2 = true} ⟨false, by simp [Covered.shown]⟩)
    _ ⟨(true, true, true), by simp, rfl⟩ _ ⟨(true, false, true), by simp, rfl⟩
  exact absurd this (by decide)

/-! ## Organizations that lose links -/

section links
open Cascade.Organization.Occupancy.LosingLinks Cascade.Reference
variable {I ε : Type} [Preorder I] {st : ε → I} {key : ε → Key} {move : ε → Prop → ℕ → ℕ} {loses : ε → Prop}

/-- Cutting the links of every state at or below `m` commutes with any test in a state that is not. -/
theorem commutes_cut {m : I} {e : ε} (h : ¬ st e ≤ m) (x : Links I × ℕ) :
    (probing st key move loses).read e (cut m x) = (probing st key move loses).read e x ∧
      (probing st key move loses).effect e (cut m x) = cut m ((probing st key move loses).effect e x) := by
  have hon : (cut m x).1.on (st e) = x.1.on (st e) := Set.ext fun a => and_iff_left h
  have hr : (probing st key move loses).read e (cut m x) = (probing st key move loses).read e x := by
    change (inEffect x.1.org ((cut m x).1.on (st e))).holds _ _ = _
    rw [hon]; rfl
  refine ⟨hr, Prod.ext (congrArg (Links.mk x.1.org) (funext fun i => ?_)) (congrArg (move e · x.2) hr)⟩
  simp only [hon]
  exact Set.ext fun a => and_right_comm

theorem reaches_unlinked {O : Org} {X ℓ b : ℕ} (h : (inEffect O ∅).holds (.reaches X ℓ) b) : O.atoms.constituent X b := by
  classical
  obtain ⟨hX, y, a, h1, h2, h3, k, -, w⟩ := h
  cases w with
  | nil => exact ⟨hX, y, h3, h1, h2⟩
  | snoc _ he => exact absurd (Finset.mem_filter.1 (Finset.mem_toList.1 he)).2 (Set.notMem_empty _)

theorem imposes_of_lasting : type_of% @Cascade.Organization.Occupancy.LosingLinks.imposes_of_lasting := by
  intro I ε _ st key move loses B t j X ℓ b ht x hx hc e he hr
  by_contra! hn
  obtain ⟨h1, h2, h3⟩ := course_map (M := probing st key move loses) (j := cut (st e)) (x := x) (t := t)
    fun e' he' => commutes_cut (hn e' he')
  rw [lasting_partIssue, settlesPresent_iff] at ht
  have hm : cut (st e) x ∈ family I B := ⟨hx.1, fun _ _ h _ ha => ⟨hx.2.1 h ha.1, fun h' => ha.2 (h.trans h')⟩, hx.2.2⟩
  have same := congrFun (ht x hx _ hm h1.symm) [e]
  rw [h2, h3] at same
  have hr' := (iff_of_eq same).1 ((congrArg (fun y : Links I × ℕ =>
    (inEffect y.1.org (y.1.on j)).holds (.reaches X ℓ) b) run_append).mp hr)
  have org (w : List ε) (z : Links I × ℕ) (c : ℕ) :
      ((probing st key move loses).final w z).1.org.atoms.constituent X c ↔ z.1.org.atoms.constituent X c := by
    induction w generalizing z with
    | nil => rfl
    | cons e w ih => exact (ih _).trans Iff.rfl
  generalize hz : (probing st key move loses).final ((probing st key move loses).asks t x) x = z at hr'
  have hoff : ((probing st key move loses).effect e (cut (st e) z)).1.on j = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun a ha => (ha.2 he).2 le_rfl
  change (inEffect z.1.org (((probing st key move loses).effect e (cut (st e) z)).1.on j)).holds (.reaches X ℓ) b at hr'
  rw [hoff] at hr'
  exact hc ((org _ x b).1 (hz ▸ reaches_unlinked hr'))

omit [Preorder I] in
theorem run_losing (w : List ε) (x : Links I × ℕ) : B5.run (losing st key).effect w x =
    (⟨x.1.org, fun i => {a | a ∈ x.1.on i ∧ ∀ e ∈ w, a ∈ x.1.on (st e)}⟩, x.2) := by
  induction w generalizing x with
  | nil => simp
  | cons e w ih =>
    refine (ih _).trans (Prod.ext (congrArg (Links.mk x.1.org) (funext fun i => Set.ext fun a => ?_)) rfl)
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, List.forall_mem_cons.2 ⟨h2 trivial, fun e he => (h3 e he).1⟩⟩, fun ⟨h1, h⟩ =>
      have h2 := h e (.head _)
      ⟨⟨h1, fun _ => h2⟩, fun e he => ⟨h e (.tail _ he), fun _ => h2⟩⟩⟩

theorem lasting_of_all : type_of% @Cascade.Organization.Occupancy.LosingLinks.lasting_of_all := by
  intro I ε st key _ w hw X ℓ b e₀ h₀
  rw [settles_lasting_preset_iff]
  intro x hx y hy h u
  have hr := (List.cons.inj (readings_append_eq_iff.1 h).2).1
  replace hr := (congrArg ((losing st key).read e₀) (run_losing w x)).symm.trans
    (hr.trans (congrArg ((losing st key).read e₀) (run_losing w y)))
  have hx2 : x.2 = b := hx.2.2
  have hy2 : y.2 = b := hy.2.2
  change (inEffect _ _).holds (key e₀) x.2 = (inEffect _ _).holds (key e₀) y.2 at hr
  rw [h₀, hx2, hy2] at hr
  have val (z : Links I × ℕ) : (B5.run (losing st key).effect u (B5.run (losing st key).effect (w ++ [e₀]) z)) =
      (⟨z.1.org, fun i => {a | a ∈ z.1.on i ∧ ∀ e' ∈ w, a ∈ z.1.on (st e')}⟩, z.2) := by
    rw [← run_append, run_losing]
    refine Prod.ext (congrArg (Links.mk z.1.org) (funext fun i => Set.ext fun a => and_congr_right fun _ => ?_)) rfl
    exact ⟨fun h e _ => h e (by simp [hw e]), fun h e _ => h e (hw e)⟩
  let F (z : Links I × ℕ) : Prop := (inEffect z.1.org (z.1.on (st e₀))).holds (.reaches X ℓ) b
  exact (congrArg F (val x)).trans (hr.trans (congrArg F (val y)).symm)

end links

end B5.Compare
