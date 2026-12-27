import Settling
import Disturbing
import CascadeMemory.Choice.Transversal.SufficiencyQueries
import CascadeMemory.Choice.Transversal.RecordSubfamilies
import CascadeMemory.Choice.Transversal.Covers
import CascadeMemory.Choice.Transversal.QuestionTrees
import CascadeMemory.Choice.Describability.AgreeSets
import CascadeMemory.Choice.Describability.AllowanceThreshold
import CascadeMemory.Choice.Describability.Obstructions
import CascadeMemory.Inquiry.Schema.RelationalContext
import CascadeMemory.Inquiry.Schema.Silence
import CascadeMemory.Inquiry.Issues.ResidualPairs
import CascadeMemory.Inquiry.Issues.PartitionDecomposition
import CascadeMemory.Inquiry.RestrictionFutures.Limits.AddedSituation
import CascadeMemory.Support.Resolution.ObstructionCatalogue
import CascadeMemory.Settling.Obstructions.ChangingAccess
import CascadeMemory.Settling.Remedies.SuppliedHypotheses
import CascadeMemory.Family.Hull.ResponseSets
import CascadeMemory.Family.Hull.Limits.Restriction
import CascadeMemory.Organization.Occupancy.LosingLinks
import CascadeMemory.State.Observation.ForgettingWords

/-! # The sample, restated with the present definitions and proved from `Shared`, `Settling`, `Disturbing` -/

set_option autoImplicit false
namespace B4.Compare
open Inquiry.Resolution B4
open Cascade.Observation (Resolves)

/-! ## One answer -/
section Constant
variable {W M A B C O : Type}

theorem mentionSome_graph (q : M → A) : mentionSome (fun m a => q m = a) = partIssue q := rfl

theorem mentionSome_down (R : M → A → Prop) (s t : Set M) (h : t ⊆ s) : s ∈ mentionSome R → t ∈ mentionSome R :=
  Exists.imp fun _ hb w hw => hb w (h hw)

theorem resolves_iff_cells_partIssue [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W) :
    Resolves Γ o q ↔ ∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q :=
  (cells_const_iff (P := fun x c => o x = c)).trans
    ⟨fun h x hx y hy e => h _ x hx y hy e rfl, fun h _ x hx y hy e e' => h x hx y hy (e.trans e'.symm)⟩ |>.symm

theorem no_confused_iff_cells [Nonempty A] (Γ : Set M) (s : M → B) (q : M → A) :
    (∀ x y, ¬ Cascade.Family.Expansion.Refinement.Confused Γ s q x y) ↔ ∀ b, Γ ∩ s ⁻¹' {b} ∈ partIssue q :=
  Iff.trans ⟨fun h x hx y hy e => by_contra fun hn => h x y ⟨hx, hy, e, hn⟩,
    fun h x y ⟨hx, hy, e, hn⟩ => hn (h x hx y hy e)⟩ (resolves_iff_cells_partIssue q s Γ)

theorem resolves_iff_inqImp [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W) :
    Resolves Γ o q ↔ Γ ∈ Cascade.Inquiry.Issues.PartitionDecomposition.inqImp (partIssue o) (partIssue q) :=
  ⟨fun h _ hT ⟨c, hc⟩ => const_iff.2 fun x hx y hy => h x (hT hx) y (hT hy) ((hc x hx).trans (hc y hy).symm),
    fun h x hx y hy e => const_iff.1 (h {x, y} (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))
      ⟨o y, by simp [e]⟩) x (by simp) y (by simp)⟩

open Cascade.Inquiry.Schema.Bridge Cascade.Inquiry.Schema.Bridge.Residual Cascade.Inquiry.Schema.OutcomeCells
variable {Adm : W → Prop} {P : W → O → Prop} {ans : W → A}

/-- `AllResolve` without the names of the answers. -/
theorem allResolve_iff : Rel.AllResolve Adm P ans ↔
    ∀ o, ∀ x ∈ {w | Adm w}, ∀ y ∈ {w | Adm w}, P x o → P y o → ans x = ans y :=
  ⟨fun h o x hx y hy hp hq => h o _ _ ⟨x, hx, rfl, hp⟩ ⟨y, hy, rfl, hq⟩,
    by rintro h o _ _ ⟨x, hx, rfl, hp⟩ ⟨y, hy, rfl, hq⟩; exact h o x hx y hy hp hq⟩

theorem allResolve_iff_partIssue [Nonempty A] :
    Rel.AllResolve Adm P ans ↔ ∀ o, {w | Adm w ∧ P w o} ∈ partIssue ans :=
  allResolve_iff.trans cells_const_iff.symm

theorem allResolve_iff_resolves_of_exact (Adm : W → Prop) (P : W → O → Prop) (ans : W → A) (obs : W → O)
    (hsel : ∀ w, Adm w → P w (obs w)) (huniq : ∀ w, Adm w → ∀ o, P w o → o = obs w) :
    Rel.AllResolve Adm P ans ↔ Resolves {w | Adm w} obs ans :=
  allResolve_iff.trans ⟨fun h x hx y hy e => h _ x hx y hy (hsel x hx) (e ▸ hsel y hy),
    fun h o x hx y hy hp hq => h x hx y hy ((huniq x hx o hp).symm.trans (huniq y hy o hq))⟩

theorem allResolve_withSilence_iff : Rel.AllResolve Adm (Rel.withSilence P) ans ↔
    Rel.AllResolve Adm P ans ∧ Resolves {w | Adm w ∧ ∀ o, ¬ P w o} (fun _ => ()) ans := by
  simp only [allResolve_iff, Option.forall, and_comm (b := Resolves _ _ _)]
  exact and_congr_left' ⟨fun h x hx y hy _ => h x hx.1 y hy.1 hx.2 hy.2,
    fun h x hx y hy hp hq => h x ⟨hx, hp⟩ y ⟨hy, hq⟩ rfl⟩

variable {Γ : Set M} {s : M → B} {q : M → A} {o : M → C}

theorem resolves_pair_iff_allResolve_cells :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ b, Rel.AllResolve (· ∈ cell Γ s b) (graph o) q := by
  simp only [allResolve_iff]
  exact ⟨fun h b c x hx y hy e e' => h x hx.1 y hy.1 (Prod.ext (hx.2.trans hy.2.symm) (e.trans e'.symm)),
    fun h x hx y hy e => h _ _ x ⟨hx, congrArg Prod.fst e⟩ y ⟨hy, rfl⟩ (congrArg Prod.snd e) rfl⟩

theorem allResolve_iff_resolves_pair (hs : Resolves Γ (fun _ => ()) s) :
    Rel.AllResolve (· ∈ Γ) (graph o) q ↔ Resolves Γ (fun m => (s m, o m)) q :=
  allResolve_iff.trans ⟨fun h x hx y hy e => h _ x hx y hy (congrArg Prod.snd e) rfl,
    fun h _ x hx y hy e e' => h x hx y hy (Prod.ext (hs x hx y hy rfl) (e.trans e'.symm))⟩

theorem needed_iff_cells : Needed Γ s q o ↔ (∀ b, Rel.AllResolve (· ∈ cell Γ s b) (graph o) q) ∧
    ∃ b, ¬ Resolves (cell Γ s b) s q := by
  rw [Needed, resolves_pair_iff_allResolve_cells, and_comm, ← not_forall]
  exact and_congr_right' (not_congr ⟨fun h b x hx y hy => h x hx.1 y hy.1,
    fun h x hx y hy e => h (s y) x ⟨hx, e⟩ y ⟨hy, rfl⟩ e⟩)

theorem rneeded_graph_iff : RNeeded Γ s q (graph o) ↔ Needed Γ s q o :=
  and_congr_right' (allResolve_iff.trans ⟨fun h x hx y hy e => h (s y, o y) x hx y hy (Prod.ext_iff.1 e) ⟨rfl, rfl⟩,
    fun h _ x hx y hy hp hq => h x hx y hy (Prod.ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm))⟩)
end Constant

/-! ## Smallest unresolved parts -/
section Obstructions
open Cascade.Support Cascade.Inquiry.RestrictionFutures Cascade.Inquiry.Issues.MentionSome
open Cascade.Support.Resolution.ObstructionCatalogue
variable {M A B P : Type}

theorem graph_obsBase_iff [Nonempty B] (q : M → B) (base O : Set M) :
    O ∈ Obs (mentionSome (fun m b => q m = b)) base ↔ ∃ x y, x ∈ base ∧ y ∈ base ∧ q x ≠ q y ∧ O = {x, y} := by
  refine (and_congr_right' (minimal_nonconst_iff (f := q) (S := O))).trans ⟨?_, ?_⟩
  · rintro ⟨h, x, y, hxy, rfl⟩
    exact ⟨x, y, h (by simp), h (by simp), hxy, rfl⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy), x, y, hxy, rfl⟩

/-- Every unresolved part of a single-answer question contains a smallest one. -/
theorem excludes_obs_iff {R : M → A → Prop} {base : Set M} (hc : ObsComplete (mentionSome R) base) (prem : P → M → Prop)
    (S : Set P) : Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome R := by
  rw [mem_iff_forall_minimal (fun _ _ => mentionSome_down R _ _) (hc _ (show fam base prem S ⊆ base from fun _ h => h.1))]
  exact ⟨fun h O hO ho => h O ⟨⟨fun _ hm => (hO hm).1, ho⟩, fun p hp m hm => (hO hm).2 p hp⟩ trivial,
    fun h O ⟨⟨hO, ho⟩, hp⟩ _ => h O (fun m hm => ⟨hO hm, fun p hpS => hp p hpS m hm⟩) ho⟩

theorem obsComplete_graph [Nonempty B] (q : M → B) (base : Set M) :
    ObsComplete (mentionSome fun m b => q m = b) base := fun T _ hT => by
  have hT' := mt (const_iff (f := q)).2 hT
  push Not at hT'
  obtain ⟨x, hx, y, hy, hxy⟩ := hT'
  exact ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.2 hy), minimal_nonconst_iff.2 ⟨x, y, hxy, rfl⟩⟩

theorem graph_obsExcludes_iff [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    Excludes (Obs (mentionSome (fun m b => q m = b)) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y :=
  (excludes_obs_iff (obsComplete_graph q base) prem S).trans const_iff

theorem pairs_excludes_iff (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y :=
  ⟨fun h x hx y hy => by_contra fun hn => h (x, y) ⟨⟨hx.1, hy.1, hn⟩, fun p hp => ⟨hx.2 p hp, hy.2 p hp⟩⟩ trivial,
    fun h _ ⟨⟨hx, hy, hn⟩, hp⟩ _ => hn (h _ ⟨hx, fun i hi => (hp i hi).1⟩ _ ⟨hy, fun i hi => (hp i hi).2⟩)⟩

theorem graph_obs_eq_pair [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    (Excludes (Obs (mentionSome (fun m b => q m = b)) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S) ∧
    (Excludes (Delta q base) (pairPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome (fun m b => q m = b)) :=
  ⟨(graph_obsExcludes_iff q base prem S).trans (pairs_excludes_iff q base prem S).symm,
    (pairs_excludes_iff q base prem S).trans const_iff.symm⟩

theorem pExcludes_iff_forall_obs {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ} (J : Set ι) :
    Excludes (Delta f D) Cascade.Support.Relevance.pairPrem (fun _ => ()) Set.univ J ↔
      ∀ c ∈ D, Excludes (Obs (mentionSome (fun x b => f x = b)) D)
        (obsPrem (fun i x => x i = c i)) (fun _ => ()) Set.univ J := by
  constructor
  · intro h c hc
    have : Nonempty γ := ⟨f c⟩
    refine (graph_obsExcludes_iff f D _ J).2 fun x hx y hy => by_contra fun hn => ?_
    exact h (x, y) ⟨⟨hx.1, hy.1, hn⟩, fun i hi => (hx.2 i hi).trans (hy.2 i hi).symm⟩ trivial
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hn⟩, hp⟩ -
    have : Nonempty γ := ⟨f x⟩
    exact hn ((graph_obsExcludes_iff f D _ J).1 (h x hx) x ⟨hx, fun _ _ => rfl⟩ y ⟨hy, fun i hi => (hp i hi).symm⟩)

theorem resolves_iff_hits (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    (hc : ObsComplete (mentionSome R) base) (S : Set P) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O, O ⊆ base → IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
  rw [← excludes_obs_iff hc]
  refine ⟨fun h O hO ho => by_contra fun hn => ?_, fun h O ⟨⟨hO, ho⟩, hp⟩ _ => ?_⟩
  · push Not at hn
    exact h O ⟨⟨hO, ho⟩, fun p hp m hm => hn m hm p hp⟩ trivial
  · obtain ⟨m, hm, p, hpS, hn⟩ := h O hO ho
    exact hn (hp p hpS m hm)

theorem perResponse_eq_obstruction (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    (hc : ObsComplete (mentionSome R) base) (C : Set P) :
    {S | S ⊆ C ∧ ∃ a, ∀ m ∈ base, ¬ R m a → (S ∩ Transversals.viol prem C m).Nonempty} =
      {S | S ⊆ C ∧ ∀ O ∈ Obs (mentionSome R) base, (S ∩ ⋃ m ∈ O, Transversals.viol prem C m).Nonempty} := by
  ext S
  refine and_congr_right fun hS => Iff.trans ?_ ((resolves_iff_hits R base prem hc S).trans ?_)
  · refine exists_congr fun a => ⟨fun h m hm => by_contra fun hn => ?_, fun h m hm hn => by_contra fun hv => hn ?_⟩
    · obtain ⟨p, hp, hv⟩ := h m hm.1 hn
      exact hv.2 (hm.2 p hp)
    · exact h m ⟨hm, fun p hp => by_contra fun hv' => hv ⟨p, hp, hS hp, hv'⟩⟩
  · refine ⟨fun h O ⟨hO, ho⟩ => ?_, fun h O hO ho => ?_⟩
    · obtain ⟨m, hm, p, hp, hv⟩ := h O hO ho
      exact ⟨p, hp, Set.mem_biUnion hm ⟨hS hp, hv⟩⟩
    · obtain ⟨p, hp, hv⟩ := h O ⟨hO, ho⟩
      obtain ⟨m, hm, hv⟩ := Set.mem_iUnion₂.1 hv
      exact ⟨m, hm, p, hp, hv.2⟩

theorem insert_criterion_needs_new : Cascade.Withdrawal.SameFuture (partIssue (id : Bool → Bool)) Set.univ
      (insert true Set.univ) ∧
    ¬ ∀ T ⊆ (Set.univ : Set Bool), (T ∈ partIssue (id : Bool → Bool) ↔ insert true T ∈ partIssue id) :=
  ⟨by simp [Cascade.Withdrawal.SameFuture], fun h => by
    have := const_iff.1 ((h {false} (Set.subset_univ _)).1 ⟨false, by simp⟩) true (by simp) false (by simp)
    exact absurd this (by decide)⟩

theorem allBut_kWitnessed_iff (n k : ℕ) : Cascade.Inquiry.Issues.ObstructionBreaking.KWitnessed k
    (mentionSome (Cascade.Inquiry.Issues.ObstructionBreaking.AllBut (W := Fin n))) ↔ n ≤ k := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨b, hb⟩ := h Set.univ fun T _ hT => by
      by_contra hn
      have : T = Set.univ := Set.eq_univ_of_forall fun b => by_contra fun hb =>
        hn ⟨b, fun w hw e => hb (e ▸ hw)⟩
      rw [this, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hT
      exact hk (by exact_mod_cast hT)
    exact hb b trivial rfl
  · exact fun hn Γ h => h Γ subset_rfl ((Set.encard_le_encard (Set.subset_univ _)).trans (by simpa using hn))

theorem restrictions_decided_iff (R : M → A → Prop) (Γ : Set M) :
    (∀ Δ ⊆ Γ, Δ.Nonempty → (Δ ∈ mentionSome R ↔ (Organization.Incidence.up R Γ).Nonempty)) ↔
      ((Organization.Incidence.up R Γ).Nonempty ∨ Organization.Incidence.exImg R Γ = ∅) := by
  constructor
  · refine fun h => or_iff_not_imp_right.2 fun he => ?_
    obtain ⟨a, m, hm, hma⟩ := Set.nonempty_iff_ne_empty.2 he
    exact (h {m} (Set.singleton_subset_iff.2 hm) ⟨m, rfl⟩).1 ⟨a, by rintro _ rfl; exact hma⟩
  · rintro (⟨a, ha⟩ | he) Δ hΔ ⟨m, hm⟩
    · exact iff_of_true ⟨a, fun x hx => ha (hΔ hx)⟩ ⟨a, ha⟩
    · have no (a : A) (h : R m a) : False := (he ▸ (⟨m, hΔ hm, h⟩ : a ∈ Organization.Incidence.exImg R Γ) : a ∈ (∅ : Set A))
      exact iff_of_false (fun ⟨a, ha⟩ => no a (ha m hm)) fun ⟨a, ha⟩ => no a (ha (hΔ hm))
end Obstructions

/-! ## Choosing tests in advance -/
section Choice
open Cascade.Choice.Transversal Cascade.Choice.Describability
variable {X ι O A : Type} {t : ι → X → O} {J : Set ι} {Γ : Set X}

theorem sufficient_partIssue_iff [Nonempty A] (q : X → A) :
    Sufficient (partIssue q) t J Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := by
  constructor
  · intro h x hx y hy hq
    by_contra hc
    push Not at hc
    exact hq (const_iff.1 (h y hy) x ⟨hx, hc⟩ y ⟨hy, fun _ _ => rfl⟩)
  · intro h x _
    refine const_iff.2 fun a ha b hb => by_contra fun hq => ?_
    obtain ⟨i, hi, hn⟩ := h a ha.1 b hb.1 hq
    exact hn ((ha.2 i hi).trans (hb.2 i hi).symm)

theorem maximal_insufficient_eq_agree {q : X → A} {M : Set ι}
    (hM : Maximal (· ∉ {J | Sufficient (partIssue q) t J Γ}) M) :
    ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ M = {i | t i x = t i y} := by
  have hn : ¬ Sufficient (partIssue q) t M Γ := hM.1
  obtain ⟨z, -⟩ : ∃ z, z ∈ Γ := by_contra fun h => hn fun x hx => (h ⟨x, hx⟩).elim
  have : Nonempty A := ⟨q z⟩
  rw [sufficient_partIssue_iff] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hq, hag⟩ := hn
  refine ⟨x, hx, y, hy, hq, hM.eq_of_subset (fun h => ?_) hag⟩
  obtain ⟨i, hi, hne⟩ := (sufficient_partIssue_iff q).1 h x hx y hy hq
  exact hne hi

/-- One list of tests suits both representations: `s = ∅` and `s = {none}` below. -/
theorem upper_of_sufficient {q : X → A} {κ : Type} {g : Set κ → Set ι} (hg : Monotone g) :
    IsUpperSet {B | Sufficient (partIssue q) t (g B) Γ} := fun B B' h hB x hx =>
  mentionSome_down (fun x a => q x = a) _ _ 
    (show jointCell t (g B') Γ x ⊆ jointCell t (g B) Γ x from fun _ hy => ⟨hy.1, fun i hi => hy.2 i (hg h hi)⟩) (hB x hx)

theorem isUpperSet_iff_exists_sufficient_tests {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : ι → X → O), F = {B | Sufficient (partIssue q) t B Set.univ} := by
  classical
  refine ⟨fun hF => ⟨{M // M ∉ F} × Bool, Set ι × Option Bool, Prod.snd,
    fun i x => (x.1.1, if i ∈ x.1.1 then none else some x.2), Set.ext fun B => ?_⟩, ?_⟩
  · refine Iff.trans ⟨?_, fun h => by_contra fun hB => ?_⟩ (sufficient_partIssue_iff _).symm
    · rintro hB ⟨⟨M, hM⟩, b⟩ - ⟨⟨M', hM'⟩, b'⟩ - hb
      obtain ⟨i, hi, hiM⟩ := Set.not_subset.1 fun h => hM (hF h hB)
      refine ⟨i, hi, fun e => ?_⟩
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      simp only [hiM, ite_false, Option.some.injEq] at e
      exact hb e
    · obtain ⟨i, hi, hne⟩ := h (⟨B, hB⟩, true) trivial (⟨B, hB⟩, false) trivial (by simp)
      exact hne (by simp [hi])
  · rintro ⟨X, O, q, t, rfl⟩
    exact upper_of_sufficient monotone_id

theorem isUpperSet_iff_exists_sufficient {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : Option ι → X → O),
      F = {B | Sufficient (partIssue q) t ({none} ∪ some '' B) Set.univ} := by
  constructor
  · rw [isUpperSet_iff_exists_sufficient_tests]
    rintro ⟨X, O, q, t, rfl⟩
    refine ⟨X, Option O, q, fun i x => i.map (t · x), Set.ext fun B => ?_⟩
    simp [sufficient_partIssue_iff]
  · rintro ⟨X, O, q, t, rfl⟩
    exact upper_of_sufficient fun _ _ h => Set.union_subset_union_right _ (Set.image_mono h)

theorem onlyTogether_not_describable :
    (∀ J K, J ⊆ K → ∀ x y, onlyTogether K x = onlyTogether K y → onlyTogether J x = onlyTogether J y) ∧
    (∀ J, Sufficient (partIssue id) onlyTogether {J} Set.univ ↔ ∀ i, i ∈ J) ∧
    ¬ Describable (ExactConverses.single onlyTogether) Set.univ
        {J | Sufficient (partIssue id) onlyTogether {J} Set.univ} := by
  have hs : ∀ J, Sufficient (partIssue id) onlyTogether {J} Set.univ ↔ ∀ i, i ∈ J := fun J => by
    rw [sufficient_partIssue_iff]
    by_cases hJ : ∀ i, i ∈ J <;> simp [onlyTogether, hJ, -Bool.forall_bool]
  refine ⟨fun J K hJK x y => ?_, hs, fun ⟨E, _, hE⟩ => ?_⟩
  · by_cases hJ : ∀ i, i ∈ J
    · simp only [onlyTogether, hJ, fun i => hJK (hJ i)]; exact id
    · simp only [onlyTogether, hJ, ite_false, implies_true]
  · -- a single test shows nothing, so no part is broken by one; but the full set breaks every part
    refine (hs ∅).1 ((hE ∅).2 fun S hS => ?_) true
    obtain ⟨i, -, x, -, y, -, hne⟩ := (hE Set.univ).1 ((hs _).2 fun _ => trivial) S hS
    have : ¬ ∀ j, j ∈ ({i} : Set Bool) := fun h => by simpa using h (!i)
    exact absurd (by simp only [ExactConverses.single, onlyTogether, this, ite_false]) hne

theorem sufficient_isNone_iff_cover {U : Type} (S : ι → Set U) (B : Set ι) :
    Sufficient (partIssue Option.isNone) (fun j (x : Option U) => ∃ u, x = some u ∧ u ∈ S j) B Set.univ ↔
      ∀ u, ∃ j ∈ B, u ∈ S j := by
  rw [sufficient_partIssue_iff]
  constructor
  · intro h u
    simpa using h none trivial (some u) trivial (by simp)
  · rintro h (_ | u) - (_ | v) - hn
    exacts [(hn rfl).elim, by simpa using h v, by simpa using h u, (hn rfl).elim]

theorem mem_separatedPairs {f : X → O} {x y : X} : s(x, y) ∈ separatedPairs f ↔ f x ≠ f y := by simp [separatedPairs]

theorem sufficient_iff_confusedPairs [Nonempty A] (q : X → A) (t : ι → X → O) (J : Set ι) (Γ : Finset X) :
    Sufficient (partIssue q) t J Γ ↔ ∀ z ∈ confusedPairs q Γ, ∃ i ∈ J, z ∈ separatedPairs (t i) := by
  classical
  rw [sufficient_partIssue_iff, Sym2.forall]
  simp only [confusedPairs, Finset.mem_filter, Finset.mk_mem_sym2_iff, mem_separatedPairs, and_imp, Finset.mem_coe]
  exact ⟨fun h x y hx hy => h x hx y hy, fun h x hx y hy => h x y hx hy⟩

/-- **Greedy length**, with `b * (1 + log (n / b))` for `(1 + log n) * b`. -/
theorem greedy_length_le {α ι : Type*} {S : ι → Set α} {B : Finset ι} {l : List ι} {P : Finset α}
    (hl : Greedy S P l) (hB : ∀ a ∈ P, ∃ j ∈ B, a ∈ S j) : (l.length : ℝ) ≤ allowance B.card P.card := by
  classical
  induction l generalizing P with
  | nil => simpa using allowance_nonneg _ _
  | cons i l ih =>
    obtain ⟨⟨a, ha, hi⟩, hmax, hl⟩ := hl
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ S i)
    have hcov : P.card ≤ B.card * (P.filter (· ∈ S i)).card := by
      refine (Finset.card_le_card (t := B.biUnion fun j => P.filter (· ∈ S j)) fun a ha => ?_).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hmax j)
      obtain ⟨j, hj, h⟩ := hB a ha
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨ha, h⟩⟩
    have := greedy_step (b := B.card) (m := (P.filter (· ∉ S i)).card)
      (c := (P.filter (· ∈ S i)).card)
      (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hi⟩⟩) (by omega)
    rw [show (P.filter (· ∉ S i)).card + (P.filter (· ∈ S i)).card = P.card by omega] at this
    rw [List.length_cons, Nat.cast_add_one]
    exact (add_le_add_left (ih hl fun a ha => hB a (Finset.mem_filter.1 ha).1) 1).trans this

theorem greedy_length_le_of_sufficient [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X} {l : List ι}
    (hl : Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l) {B : Finset ι}
    (hB : Sufficient (partIssue q) t B Γ) : (l.length : ℝ) ≤ (1 + Real.log (confusedPairs q Γ).card) * B.card :=
  (greedy_length_le hl ((sufficient_iff_confusedPairs q t B Γ).1 hB)).trans (allowance_le _ _)

/-- A greedy list goes on until it covers. -/
theorem greedy_extend {α : Type*} {S : ι → Set α} {l : List ι} {P : Finset α} (hl : Greedy S P l)
    (hS : ∀ a ∈ P, ∃ j, a ∈ S j) : ∃ l', Greedy S P (l ++ l') ∧ ∀ a ∈ P, ∃ j ∈ l ++ l', a ∈ S j := by
  classical
  have tail {i : ι} {l : List ι} {P : Finset α} (h : ∀ a ∈ P.filter (· ∉ S i), ∃ j ∈ l, a ∈ S j) :
      ∀ a ∈ P, ∃ j ∈ i :: l, a ∈ S j := fun a ha => by
    by_cases hi : a ∈ S i
    · exact ⟨i, by simp, hi⟩
    · exact (h a (Finset.mem_filter.2 ⟨ha, hi⟩)).imp fun _ h => ⟨.tail _ h.1, h.2⟩
  induction l generalizing P with
  | cons i l ih =>
    obtain ⟨l', hg, hc⟩ := ih hl.2.2 fun a ha => hS a (Finset.mem_filter.1 ha).1
    exact ⟨l', ⟨hl.1, hl.2.1, hg⟩, tail hc⟩
  | nil =>
    clear hl
    induction P using Finset.strongInduction with
    | H P ih =>
      obtain rfl | ⟨a, ha⟩ := P.eq_empty_or_nonempty
      · exact ⟨[], trivial, by simp⟩
      obtain ⟨j, hj⟩ := hS a ha
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.Finite.exists_maximal (s := Set.range fun j => (P.filter (· ∈ S j)).card)
        ((Set.finite_le_nat P.card).subset (by rintro _ ⟨j, rfl⟩; exact Finset.card_filter_le _ _)) ⟨_, j, rfl⟩
      have hmax (k : ι) : (P.filter (· ∈ S k)).card ≤ (P.filter (· ∈ S i)).card :=
        (le_total _ _).elim id fun h => hi ⟨k, rfl⟩ h
      obtain ⟨b, hb⟩ := Finset.card_pos.1 ((Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hj⟩⟩).trans_le (hmax j))
      obtain ⟨hbP, hbi⟩ := Finset.mem_filter.1 hb
      obtain ⟨l', hg, hc⟩ := ih (P.filter (· ∉ S i)) (Finset.filter_ssubset.2 ⟨b, hbP, by simpa using hbi⟩)
        fun a ha => hS a (Finset.mem_filter.1 ha).1
      exact ⟨i :: l', ⟨⟨b, hbP, hbi⟩, hmax, hg⟩, tail hc⟩

theorem greedy_exists_sufficient_append [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X} {l : List ι}
    (hl : Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l) {J : Set ι}
    (hJ : Sufficient (partIssue q) t J Γ) :
    ∃ l', Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) (l ++ l') ∧
      Sufficient (partIssue q) t {i | i ∈ l ++ l'} Γ :=
  (greedy_extend hl fun z hz => ((sufficient_iff_confusedPairs q t J Γ).1 hJ z hz).imp fun _ h => h.2).imp
    fun _ h => ⟨h.1, (sufficient_iff_confusedPairs q t _ Γ).2 h.2⟩

/-- Partial: rests on `Cascade.Records.Determination.recordsDetermine_iff`. -/
theorem sufficient_records_iff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) (J : Finset κ) :
    Sufficient (partIssue fun w : (ι → Bool) → ℚ => Cascade.Records.Determination.Reliability.P w Q)
      (fun j w => (⟨R j, Cascade.Records.Determination.record w (R j)⟩ : Σ S : Finset ι, (S → Bool) → ℚ)) (↑J)
      {w | ∀ ω, 0 ≤ w ω} ↔ ∀ T, Cascade.Records.Determination.coeff Q T ≠ 0 → ∃ j ∈ J, T ⊆ R j := by
  have := Cascade.Records.Determination.recordsDetermine_iff (fun j : J => R j) Q
  simp only [Subtype.exists, exists_prop] at this
  rw [sufficient_partIssue_iff, ← this]
  refine ⟨fun h μ ν hμ hν _ _ hr => by_contra fun hc => ?_, fun h μ hμ ν hν hne => by_contra fun hc => ?_⟩
  · obtain ⟨i, hi, hx⟩ := h μ hμ ν hν hc
    exact hx (by rw [hr ⟨i, hi⟩])
  · push Not at hc
    exact hne (h μ ν hμ hν (by simp) (by simp) fun i => eq_of_heq (Sigma.mk.inj (hc i i.2)).2)
end Choice
end B4.Compare
