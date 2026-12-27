import Adapters

/-! # Comparison: the sample restated with the original definitions and proved through `Premises` and `Adapters`.
`Match.lean` checks that each statement is the original one. -/

set_option autoImplicit false

namespace B3.R

open Cascade Cascade.Support Cascade.Withdrawal
open _root_.Inquiry.Resolution (Issue mentionSome partIssue)
open Cascade.Observation (Resolves)
open Cascade.Choice.Transversal (Sufficient)
open Cascade.Settling Cascade.Settling.Remedies

/-! ## Readings that are functions or relations -/
section readings
open Cascade.Inquiry.Schema.Bridge Cascade.Inquiry.Schema.OutcomeCells Cascade.Family.Expansion.Refinement

theorem mentionSome_graph {M A : Type} (q : M → A) : (mentionSome fun m a => q m = a) = partIssue q := rfl

theorem mentionSome_down {M A : Type} (R : M → A → Prop) (s t : Set M) (h : t ⊆ s) (hs : s ∈ mentionSome R) :
    t ∈ mentionSome R := resolved_mono h hs

theorem resolves_iff_cells_partIssue {W A O : Type} [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W) :
    Resolves Γ o q ↔ ∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q := resolves_iff_cells

theorem allResolve_iff_partIssue {W O A : Type} {Adm : W → Prop} {P : W → O → Prop} {ans : W → A} [Nonempty A] :
    Rel.AllResolve Adm P ans ↔ ∀ o, {w | Adm w ∧ P w o} ∈ partIssue ans := by
  have := report_iff ans {w | Adm w} P
  simp only [fam, Set.mem_singleton_iff, forall_eq] at this
  exact allResolve_iff.trans this.symm

theorem allResolve_iff_resolves_of_exact {W O A : Type} (Adm : W → Prop) (P : W → O → Prop) (ans : W → A)
    (obs : W → O) (h1 : ∀ w, Adm w → P w (obs w)) (h2 : ∀ w, Adm w → ∀ o, P w o → o = obs w) :
    Rel.AllResolve Adm P ans ↔ Resolves {w | Adm w} obs ans := by
  rw [allResolve_iff, resolves_iff_reports]
  exact forall_congr' fun o => ⟨fun h x hx y hy e e' => h x hx y hy (e ▸ h1 x hx) (e' ▸ h1 y hy),
    fun h x hx y hy e e' => h x hx y hy (h2 x hx o e).symm (h2 y hy o e').symm⟩

theorem allResolve_withSilence_iff {W O A : Type} {Adm : W → Prop} {P : W → O → Prop} {ans : W → A} :
    Rel.AllResolve Adm (Rel.withSilence P) ans ↔
      Rel.AllResolve Adm P ans ∧ Resolves {w | Adm w ∧ ∀ o, ¬ P w o} (fun _ => ()) ans := by
  simp only [allResolve_iff, Option.forall]
  rw [and_comm]
  exact and_congr_right fun _ => ⟨fun h x hx y hy _ => h x hx.1 y hy.1 hx.2 hy.2,
    fun h x hx y hy e e' => h x ⟨hx, e⟩ y ⟨hy, e'⟩ rfl⟩

theorem resolves_iff_inqImp {W A O : Type} [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W) :
    Resolves Γ o q ↔ Γ ∈ Cascade.Inquiry.Issues.PartitionDecomposition.inqImp (partIssue o) (partIssue q) := by
  constructor
  · rintro h T hT ⟨c, hc⟩
    exact resolved_iff_alike.2 fun x hx y hy => h x (hT hx) y (hT hy) ((hc x hx).trans (hc y hy).symm)
  · intro h
    exact resolves_iff_cells.2 fun c => h _ Set.inter_subset_left ⟨c, fun _ hx => hx.2⟩

theorem no_confused_iff_cells {M A B : Type} [Nonempty A] (Γ : Set M) (s : M → B) (q : M → A) :
    (∀ x y, ¬ Confused Γ s q x y) ↔ ∀ b, Γ ∩ s ⁻¹' {b} ∈ partIssue q := by
  rw [← resolves_iff_cells]
  exact ⟨fun h x hx y hy e => by_contra fun hn => h x y ⟨hx, hy, e, hn⟩, fun h x y ⟨hx, hy, e, hn⟩ => hn (h x hx y hy e)⟩

theorem allResolve_iff_resolves_pair {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C}
    (hs : Resolves Γ (fun _ => ()) s) :
    Rel.AllResolve (fun x => x ∈ Γ) (Residual.graph o) q ↔ Resolves Γ (fun m => (s m, o m)) q := by
  rw [allResolve_iff, ← resolves_iff_reports (Γ := Γ)]
  exact ⟨fun h x hx y hy e => h x hx y hy (congrArg Prod.snd e),
    fun h x hx y hy e => h x hx y hy (Prod.ext (hs x hx y hy rfl) e)⟩

theorem resolves_pair_iff_allResolve_cells {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ b, Rel.AllResolve (fun x => x ∈ cell Γ s b) (Residual.graph o) q := by
  simp only [allResolve_iff]
  exact ⟨fun h b c x hx y hy e e' => h x hx.1 y hy.1 (Prod.ext (hx.2.trans hy.2.symm) (e.trans e'.symm)),
    fun h x hx y hy e => h _ _ x ⟨hx, rfl⟩ y ⟨hy, (congrArg Prod.fst e).symm⟩ rfl (congrArg Prod.snd e).symm⟩

theorem needed_iff_cells {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    Residual.Needed Γ s q o ↔ (∀ b, Rel.AllResolve (fun x => x ∈ cell Γ s b) (Residual.graph o) q) ∧
      ∃ b, ¬ Resolves (cell Γ s b) s q := by
  rw [Residual.Needed, resolves_pair_iff_allResolve_cells, and_comm, ← not_forall]
  exact and_congr_right fun _ => not_congr ⟨fun h b x hx y hy => h x hx.1 y hy.1,
    fun h x hx y hy e => h (s x) x ⟨hx, rfl⟩ y ⟨hy, e.symm⟩ e⟩

theorem rneeded_graph_iff {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C} :
    Residual.RNeeded Γ s q (Residual.graph o) ↔ Residual.Needed Γ s q o := by
  refine and_congr_right fun _ => ?_
  rw [allResolve_iff, resolves_iff_reports]
  exact forall_congr' fun c => forall₂_congr fun x _ => forall₂_congr fun y _ => by
    simp only [Residual.beside, Residual.graph, Prod.ext_iff]

end readings

/-! ## Batteries -/
section batteries
open Cascade.Choice.Transversal Cascade.Choice.Describability

theorem sufficient_partIssue_iff {X ι O : Type} {t : ι → X → O} {J : Set ι} {Γ : Set X} {A : Type} [Nonempty A]
    (q : X → A) : Sufficient (partIssue q) t J Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y :=
  sufficient_part q t J Γ

theorem maximal_insufficient_eq_agree {X ι O : Type} {t : ι → X → O} {Γ : Set X} {A : Type} {q : X → A} {M : Set ι}
    (hM : Maximal (fun x => x ∉ {J | Sufficient (partIssue q) t J Γ}) M) :
    ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ M = {i | t i x = t i y} := by
  have hn : ¬ Sufficient (partIssue q) t M Γ := hM.1
  rw [sufficient_part] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hq, ha⟩ := hn
  refine ⟨x, hx, y, hy, hq, hM.eq_of_subset (fun h => ?_) ha⟩
  obtain ⟨i, hi, hne⟩ := (sufficient_part q t _ Γ).1 h x hx y hy hq
  exact hne hi

theorem onlyTogether_not_describable :
    (∀ J K : Set Bool, J ⊆ K → ∀ x y, onlyTogether K x = onlyTogether K y → onlyTogether J x = onlyTogether J y) ∧
    (∀ J : Set Bool, Sufficient (partIssue id) onlyTogether {J} Set.univ ↔ ∀ i, i ∈ J) ∧
    ¬ Describable (ExactConverses.single onlyTogether) Set.univ
        {J | Sufficient (partIssue id) onlyTogether {J} Set.univ} := by
  have hs (J : Set Bool) : Sufficient (partIssue id) onlyTogether {J} Set.univ ↔ ∀ i, i ∈ J := by
    rw [sufficient_part]
    by_cases hJ : ∀ i, i ∈ J <;> simp [onlyTogether, hJ, -Bool.forall_bool]
  refine ⟨fun J K h x y => ?_, hs, fun ⟨E, _, hE⟩ => ?_⟩
  · by_cases hJ : ∀ i, i ∈ J
    · simp only [onlyTogether, hJ, fun i => h (hJ i)]; exact id
    · simp only [onlyTogether, hJ, ite_false, implies_true]
  · -- alone, neither test ever tells two situations apart, so there is no group to be broken, and nothing is enough
    have alone (i x y : Bool) : ExactConverses.single onlyTogether i x = ExactConverses.single onlyTogether i y := by
      have : ¬ ∀ j, j ∈ ({i} : Set Bool) := fun h => by simpa using h (!i)
      simp only [ExactConverses.single, onlyTogether, this, ite_false]
    refine (hs ∅).1 ((hE ∅).2 fun S hS => ?_) «true»
    obtain ⟨i, -, x, -, y, -, h⟩ := (hE Set.univ).1 ((hs _).2 fun _ => trivial) S hS
    exact (h (alone i x y)).elim

theorem isUpperSet_iff_exists_sufficient {ι : Type} {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : Option ι → X → O),
      F = {B | Sufficient (partIssue q) t ({none} ∪ some '' B) Set.univ} := by
  constructor
  · intro hF
    refine ⟨{M // M ∉ F} × Bool, Set ι × Prop, Prod.snd,
      fun i x => i.elim (x.1.1, False) fun i => (∅, i ∉ x.1.1 ∧ x.2 = true), Set.ext fun B => ?_⟩
    refine Iff.trans ?_ (sufficient_part _ _ _ _).symm
    constructor
    · rintro hB ⟨⟨M, hM⟩, b⟩ - ⟨⟨M', hM'⟩, b'⟩ - hb
      by_cases he : M = M'
      · subst he
        obtain ⟨i, hi, hiM⟩ := Set.not_subset.1 fun h => hM (hF h hB)
        refine ⟨some i, .inr ⟨i, hi, rfl⟩, ?_⟩
        cases b <;> cases b' <;> simp_all
      · exact ⟨none, .inl rfl, by simp [he]⟩
    · intro h
      by_contra hB
      obtain ⟨_, rfl | ⟨i, hi, rfl⟩, hne⟩ := h (⟨B, hB⟩, true) trivial (⟨B, hB⟩, false) trivial (by simp)
      · exact hne rfl
      · exact hne (by simp [hi])
  · rintro ⟨X, O, q, t, rfl⟩ B B' h hB
    exact sufficient_more (down_part q) (Set.union_subset_union_right _ (Set.image_mono h)) hB

theorem isUpperSet_iff_exists_sufficient_tests {ι : Type} {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : ι → X → O),
      F = {B | Sufficient (partIssue q) t B Set.univ} := by
  classical
  constructor
  · intro hF
    -- the situations are the insufficient batteries, each with two answers; a test outside the battery tells all
    refine ⟨{M // M ∉ F} × Bool, Set ι × Option Bool, Prod.snd,
      fun i x => (x.1.1, if i ∈ x.1.1 then none else some x.2), Set.ext fun B => ?_⟩
    refine Iff.trans ?_ (sufficient_part _ _ _ _).symm
    constructor
    · rintro hB ⟨⟨M, hM⟩, b⟩ - ⟨⟨M', hM'⟩, b'⟩ - hb
      obtain ⟨i, hi, hiM⟩ := Set.not_subset.1 fun h => hM (hF h hB)
      refine ⟨i, hi, fun e => hb ?_⟩
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      simpa only [hiM, ite_false, Option.some.injEq] using e
    · intro h
      by_contra hB
      obtain ⟨i, hi, hne⟩ := h (⟨B, hB⟩, true) trivial (⟨B, hB⟩, false) trivial (by simp)
      exact hne (by simp [hi])
  · rintro ⟨X, O, q, t, rfl⟩ B B' h hB
    exact sufficient_more (down_part q) h hB

theorem sufficient_iff_confusedPairs {X A ι O : Type} [Nonempty A] (q : X → A) (t : ι → X → O) (J : Set ι)
    (Γ : Finset X) :
    Sufficient (partIssue q) t J Γ ↔ ∀ z ∈ confusedPairs q Γ, ∃ i ∈ J, z ∈ separatedPairs (t i) :=
  sufficient_iff_pairs_met q t J Γ

theorem sufficient_isNone_iff_cover {U ι : Type} (S : ι → Set U) (B : Set ι) :
    Sufficient (partIssue Option.isNone) (fun j (x : Option U) => ∃ u, x = some u ∧ u ∈ S j) B Set.univ ↔
      ∀ u, ∃ j ∈ B, u ∈ S j := by
  rw [sufficient_part]
  constructor
  · intro h u
    simpa using h none trivial (some u) trivial (by simp)
  · rintro h (_ | u) - (_ | v) - hne
    · exact (hne rfl).elim
    · simpa using h v
    · simpa using h u
    · exact (hne rfl).elim

theorem sufficient_records_iff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) (J : Finset κ) :
    Sufficient (partIssue fun w => Cascade.Records.Determination.Reliability.P w Q)
      (fun j w => (⟨R j, Cascade.Records.Determination.record w (R j)⟩ : Σ S : Finset ι, (S → Bool) → ℚ)) (↑J)
      {w | ∀ ω, 0 ≤ w ω} ↔
    ∀ T, Cascade.Records.Determination.coeff Q T ≠ 0 → ∃ j ∈ J, T ⊆ R j := by
  have := Cascade.Records.Determination.recordsDetermine_iff (fun j : J => R j) Q
  simp only [Cascade.Records.Determination.RecordsDetermineOn, Cascade.Records.Determination.SameRecords,
    Subtype.exists, Set.mem_univ, not_true, false_imp_iff, implies_true, true_imp_iff, exists_prop,
    Subtype.forall] at this
  rw [sufficient_part, ← this]
  constructor
  · intro h μ ν hμ hν hr
    by_contra hc
    obtain ⟨i, hi, hx⟩ := h μ hμ ν hν hc
    exact hx (by rw [hr i hi])
  · intro h μ hμ ν hν hne
    by_contra hc
    push Not at hc
    exact hne (h μ ν hμ hν fun i hi => eq_of_heq (Sigma.mk.inj (hc i hi)).2)

theorem Greedy.length_le_of_sufficient {X A ι O : Type} [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X}
    {l : List ι} (hl : Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l) {B : Finset ι}
    (hB : Sufficient (partIssue q) t B Γ) :
    (l.length : ℝ) ≤ (1 + Real.log (confusedPairs q Γ).card) * B.card :=
  greedy_length hl ((sufficient_iff_pairs_met q t B Γ).1 hB)

theorem Greedy.exists_sufficient_append {X A ι O : Type} [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X}
    {l : List ι} (hl : Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l) {J : Set ι}
    (hJ : Sufficient (partIssue q) t J Γ) :
    ∃ l', Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) (l ++ l') ∧
      Sufficient (partIssue q) t {i | i ∈ l ++ l'} Γ := by
  obtain ⟨l', hg, hc⟩ := greedy_extend hl fun z hz =>
    ((sufficient_iff_pairs_met q t J Γ).1 hJ z hz).imp fun _ h => h.2
  exact ⟨l', hg, (sufficient_iff_pairs_met q t _ Γ).2 hc⟩

end batteries

/-! ## Blocks and exclusion -/
section blocks
open Cascade.Inquiry.RestrictionFutures Cascade.Inquiry.Issues.MentionSome Cascade.Support.Resolution

theorem graph_obsBase_iff {M B : Type} [Nonempty B] (q : M → B) (base O : Set M) :
    O ∈ Obs (mentionSome fun m b => q m = b) base ↔ ∃ x y, x ∈ base ∧ y ∈ base ∧ q x ≠ q y ∧ O = {x, y} := by
  refine (and_congr_right fun _ => blocks_iff_pair q O).trans ⟨?_, ?_⟩
  · rintro ⟨hO, x, y, hxy, rfl⟩
    exact ⟨x, y, hO (.inl rfl), hO (.inr rfl), hxy, rfl⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy), x, y, hxy, rfl⟩

theorem graph_obsExcludes_iff {M B P : Type} [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop)
    (S : Set P) :
    Excludes (Obs (mentionSome fun m b => q m = b) base) (ObstructionCatalogue.obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ x ∈ fam base prem S, ∀ y ∈ fam base prem S, q x = q y :=
  (excludes_blocks_iff (down_part q) (fun T _ => pair_complete q T) prem S).trans resolved_iff_alike

theorem graph_obs_eq_pair {M B P : Type} [Nonempty B] (q : M → B) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    (Excludes (Obs (mentionSome fun m b => q m = b) base) (ObstructionCatalogue.obsPrem prem) (fun _ => ()) Set.univ S ↔
      Excludes (Delta q base) (ObstructionCatalogue.pairPrem prem) (fun _ => ()) Set.univ S) ∧
    (Excludes (Delta q base) (ObstructionCatalogue.pairPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome fun m b => q m = b) := by
  have h : Excludes (Delta q base) (ObstructionCatalogue.pairPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome fun m b => q m = b := by
    rw [no_pair_left]
    constructor
    · exact fun h x hx y hy => by_contra fun hn => h (x, y) ⟨⟨hx.1, hy.1, hn⟩, fun p hp => ⟨hx.2 p hp, hy.2 p hp⟩⟩ trivial
    · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hn⟩, hp⟩ -
      exact hn (h x ⟨hx, fun p h => (hp p h).1⟩ y ⟨hy, fun p h => (hp p h).2⟩)
  exact ⟨(excludes_blocks_iff (down_part q) (fun T _ => pair_complete q T) prem S).trans h.symm, h⟩

theorem pExcludes_iff_forall_obs {ι β γ : Type} {D : Set (ι → β)} {f : (ι → β) → γ} (J : Set ι) :
    Excludes (Delta f D) Cascade.Support.Relevance.pairPrem (fun _ => ()) Set.univ J ↔
      ∀ c ∈ D, Excludes (Obs (mentionSome fun x b => f x = b) D)
        (ObstructionCatalogue.obsPrem fun i x => x i = c i) (fun _ => ()) Set.univ J := by
  -- the coordinates are a battery of tests
  have h := everywhere_iff f D (facts fun i (x : ι → β) => x i) J fun _ _ _ _ => rfl
  refine Iff.trans ?_ (h.symm.trans (forall₂_congr fun c _ => ?_))
  · constructor
    · exact fun h x hx y hy e => by_contra fun hn => h (y, x) ⟨⟨hy, hx, hn⟩, e⟩ trivial
    · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hn⟩, e⟩ -
      exact hn (h y hy x hx e)
  · have : Nonempty γ := ⟨f c⟩
    exact (excludes_blocks_iff (down_part f) (fun T _ => pair_complete f T) _ J).symm

theorem resolves_iff_hits {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    (hc : ObsComplete (mentionSome R) base) (S : Set P) :
    fam base prem S ∈ mentionSome R ↔
      ∀ O ⊆ base, IsObstruction (mentionSome R) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m :=
  resolved_iff_excludes (down R) hc prem S

theorem perResponse_eq_obstruction {M A P : Type} (R : M → A → Prop) (base : Set M) (prem : P → M → Prop)
    (hc : ObsComplete (mentionSome R) base) (C : Set P) :
    {S | S ⊆ C ∧ ∃ a, ∀ m ∈ base, ¬ R m a → (S ∩ Transversals.viol prem C m).Nonempty} =
      {S | S ⊆ C ∧ ∀ O ∈ Obs (mentionSome R) base, (S ∩ ⋃ m ∈ O, Transversals.viol prem C m).Nonempty} := by
  refine Set.ext fun S => and_congr_right fun hS => ?_
  refine Iff.trans (b := fam base prem S ∈ mentionSome R) ?_ ((resolved_iff_excludes (down R) hc prem S).trans ?_)
  · refine exists_congr fun a => ⟨fun h m hm => by_contra fun hn => ?_, fun h m hm hn => by_contra fun hv => hn ?_⟩
    · obtain ⟨p, hp, hv⟩ := h m hm.1 hn
      exact hv.2 (hm.2 p hp)
    · exact h m ⟨hm, fun p hp => by_contra fun hq => hv ⟨p, hp, hS hp, hq⟩⟩
  · constructor
    · rintro h K ⟨hK, hb⟩
      obtain ⟨m, hm, p, hp, hq⟩ := h K hK hb
      exact ⟨p, hp, Set.mem_biUnion hm ⟨hS hp, hq⟩⟩
    · intro h K hK hb
      obtain ⟨p, hp, hv⟩ := h K ⟨hK, hb⟩
      obtain ⟨m, hm, hv⟩ := Set.mem_iUnion₂.1 hv
      exact ⟨m, hm, p, hp, hv.2⟩

theorem allBut_kWitnessed_iff (n k : ℕ) :
    Cascade.Inquiry.Issues.ObstructionBreaking.KWitnessed k
      (mentionSome (Cascade.Inquiry.Issues.ObstructionBreaking.AllBut (W := Fin n))) ↔ n ≤ k := by
  have card (T : Set (Fin n)) : T.encard ≤ n := (Set.encard_le_encard (Set.subset_univ T)).trans (by simp [Set.encard_univ])
  constructor
  · intro h
    by_contra hk
    obtain ⟨a, ha⟩ := h Set.univ fun T _ hT => by
      by_contra hn
      have : T = Set.univ := Set.eq_univ_of_forall fun a => by_contra fun ha => hn ⟨a, fun m hm e => ha (e ▸ hm)⟩
      rw [this, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hT
      exact hk (by exact_mod_cast hT)
    exact ha a trivial rfl
  · exact fun h Γ hΓ => hΓ Γ subset_rfl ((card Γ).trans (by exact_mod_cast h))

theorem insert_criterion_needs_new :
    SameFuture (partIssue (id : Bool → Bool)) Set.univ (insert true Set.univ) ∧
      ¬ ∀ T ⊆ (Set.univ : Set Bool), (T ∈ partIssue id ↔ insert true T ∈ partIssue id) := by
  refine ⟨by simp [SameFuture], fun h => ?_⟩
  have := resolved_iff_alike.1 ((h {false} (Set.subset_univ _)).1 ⟨false, by simp⟩) true (by simp) false (by simp)
  cases this

theorem restrictions_decided_iff {M A : Type} (R : M → A → Prop) (Γ : Set M) :
    (∀ Δ ⊆ Γ, Δ.Nonempty → (Δ ∈ mentionSome R ↔ (Organization.Incidence.up R Γ).Nonempty)) ↔
      (Organization.Incidence.up R Γ).Nonempty ∨ Organization.Incidence.exImg R Γ = ∅ := by
  constructor
  · refine fun h => or_iff_not_imp_right.2 fun hE => ?_
    obtain ⟨a, m, hm, ha⟩ := Set.nonempty_iff_ne_empty.2 hE
    exact (h {m} (Set.singleton_subset_iff.2 hm) ⟨m, rfl⟩).1 ⟨a, by rintro _ rfl; exact ha⟩
  · rintro (hU | hE) Δ hΔ ⟨m, hm⟩
    · exact iff_of_true (resolved_mono (R := R) hΔ hU) hU
    · have none (a : A) (h : R m a) : False := by
        have : a ∈ Organization.Incidence.exImg R Γ := ⟨m, hΔ hm, h⟩
        rw [hE] at this; exact this
      exact iff_of_false (fun ⟨a, ha⟩ => none a (ha m hm)) fun ⟨a, ha⟩ => none a (ha (hΔ hm))

theorem hull_does_not_update : ∃ F G : Set (Set Bool), Cascade.Family.hull F = Cascade.Family.hull G ∧
    F \ {{true}} ∈ mentionSome (fun S a => a ∈ S) ∧ G \ {{true}} ∉ mentionSome (fun S a => a ∈ S) ∧
    Cascade.Family.hull (F \ {{true}}) ≠ Cascade.Family.hull (G \ {{true}}) := by
  have h0 : (∅ : Set Bool) ∈ ({∅, {false}, {true}} : Set (Set Bool)) \ {{true}} :=
    ⟨by simp, (Set.singleton_ne_empty true).symm⟩
  have hF : ∀ S ∈ ({{false}, {true}} : Set (Set Bool)) \ {{true}}, false ∈ S := by
    rintro S ⟨rfl | hS, hn⟩
    exacts [rfl, (hn hS).elim]
  refine ⟨{{false}, {true}}, {∅, {false}, {true}}, ?_, ⟨false, hF⟩, fun ⟨a, ha⟩ => ha ∅ h0, fun h => ?_⟩
  · refine Prod.ext (Set.ext fun b => ?_) (Set.ext fun b => ?_) <;> cases b <;> simp [Cascade.Family.hull]
  · have e : ⋂₀ (({{false}, {true}} : Set (Set Bool)) \ {{true}}) = ⋂₀ ({∅, {false}, {true}} \ {{true}}) :=
      congrArg Prod.fst h
    exact (e ▸ Set.mem_sInter.2 hF : false ∈ ⋂₀ (({∅, {false}, {true}} : Set (Set Bool)) \ {{true}})) ∅ h0

end blocks

/-! ## Procedures -/
section procedures
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Choice.Transversal.Allowance Cascade.Choice.Describability

theorem settleable_iff_no_obstruction {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Finset ι) (Γ : Set X) : (∃ n, Settleable R t (↑A) n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (↑A) Δ → Δ ∈ mentionSome R := by
  simp only [settleable_iff_get]
  constructor
  · rintro ⟨n, h⟩ Δ hΔ hne hs
    by_contra hd
    exact not_get_of_inseparable hne hs hd n (h.anti (fun _ _ => resolved_mono) hΔ)
  · exact fun h => ⟨_, get_of_finite ⟨Classical.arbitrary Y, fun _ h => h.elim⟩ A subset_rfl Γ h⟩

theorem residue_le_iff {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} {k : ℕ∞} :
    residue R t A n Γ ≤ k ↔ Settleable (orAmong R k) t A n Γ := by
  refine ⟨fun h => ?_, fun h => sInf_le h⟩
  have hne : {k | Settleable (orAmong R k) t A n Γ}.Nonempty := ⟨⊤, (get_orAmong ..).2 (can_of_done (.inr le_top) n)⟩
  exact (get_orAmong ..).2 (((get_orAmong ..).1 (csInf_mem hne)).anti
    (fun _ _ hs => Or.imp (resolved_mono hs) fun h' => (Set.encard_le_encard hs).trans (h'.trans h)) subset_rfl)

theorem residue_eq_zero_iff {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}
    [Nonempty Y] : residue R t A n Γ = 0 ↔ Settleable R t A n Γ := by
  rw [← nonpos_iff_eq_zero, residue_le_iff, get_orAmong, settleable_iff_get]
  refine ⟨fun h => h.anti (fun Δ Δ' hs hd => resolved_mono hs (hd.elim id fun h => ?_)) subset_rfl,
    fun h => h.anti (fun _ _ hs hd => .inl (resolved_mono hs hd)) subset_rfl⟩
  obtain rfl := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 h)
  exact ⟨Classical.arbitrary Y, fun _ h => h.elim⟩

theorem exists_report_zero_iff_cover {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    (Γ : Set X) (k : ℕ∞) : (∃ (β : Type) (f : X → β), ReportSuffices R t A 0 Γ f ∧ (f '' Γ).encard ≤ k) ↔
      ∃ S : Set Y, S.encard ≤ k ∧ ∀ x ∈ Γ, ∃ y ∈ S, R x y := by
  classical
  constructor
  · rintro ⟨β, f, hf, hk⟩
    choose y hy using fun b => (settleable_iff_get R t A 0 _).1 (hf b)
    exact ⟨y '' (f '' Γ), (Set.encard_image_le _ _).trans hk,
      fun x hx => ⟨y (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, hy (f x) x ⟨hx, rfl⟩⟩⟩
  · rintro ⟨S, hk, hS⟩
    choose! f hfS hf using hS
    exact ⟨Y, f, fun b => (settleable_iff_get R t A 0 _).2 ⟨b, by rintro x ⟨hx, rfl⟩; exact hf x hx⟩,
      (Set.encard_le_encard (by rintro _ ⟨x, hx, rfl⟩; exact hfS x hx)).trans hk⟩

theorem forall_not_settleableFrom_iff {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι}
    {next : Q → ι → O → Q} {q : Q} {Γ : Set X} (h : ∀ q, ∀ i ∈ acc q, (Set.range (t i)).Finite) :
    (∀ n, ¬ SettleableFrom R t acc next q n Γ) ↔ ∃ C : Set (Q × Set X), (q, Γ) ∈ C ∧
      ∀ s ∈ C, s.2 ∉ mentionSome R ∧ ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, cell t s.2 i o) ∈ C := by
  simp only [settleableFrom_iff_go]
  exact forall_not_can_iff (go_bound h) (q, Γ)

theorem settleableOn_of_recurs {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {T : ℕ → Set ι} {U : Set ι} {n : ℕ}
    {Γ : Set X} {W m : ℕ} (hT : ∀ d, (T d).Nonempty) (hU : ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w))
    (hm : n * (W + 1) ≤ m) (h : Settleable R t U n Γ) : SettleableOn R t T m Γ := by
  rw [settleable_iff_get] at h
  rw [SettleableOn, settleableFrom_iff_go]
  refine Can.mono hm ?_
  clear hm m
  induction n generalizing T Γ with
  | zero =>
    replace h : Γ ∈ mentionSome R := h
    exact can_of_done (done := fun s : (ℕ → Set ι) × Set X => s.2 ∈ mentionSome R) h _
  | succ n ih =>
    obtain h | ⟨i, hi, h⟩ := h
    · exact can_of_done (done := fun s : (ℕ → Set ι) × Set X => s.2 ∈ mentionSome R) h _
    obtain ⟨w, hw, hiw⟩ := hU i hi 0
    rw [zero_add] at hiw
    -- until `i` comes up, any test will do
    suffices key : ∀ (w : ℕ) (T : ℕ → Set ι) (Γ' : Set X), Γ' ⊆ Γ → (∀ d, (T d).Nonempty) →
        (∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w)) → i ∈ T w →
        Go (· ∈ mentionSome R) t (fun T : ℕ → Set ι => T 0) (fun T _ _ d => T (d + 1)) (n * (W + 1) + w + 1) (T, Γ') by
      exact (key w T Γ subset_rfl hT hU hiw).mono (by rw [Nat.succ_mul]; omega)
    clear hiw hw w hT hU T
    have shift {T : ℕ → Set ι} (hU : ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w)) :
        ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ (fun d => T (d + 1)) (d + w) := fun i hi d =>
      (hU i hi (d + 1)).imp fun w hw => ⟨hw.1, by simpa only [Nat.add_right_comm] using hw.2⟩
    intro w
    induction w with
    | zero =>
      intro T Γ' hΓ hT hU hi
      exact .inr ⟨i, hi, fun o => ih (T := fun d => T (d + 1)) (fun d => hT _) (shift hU)
        (Go.anti (fun _ _ => resolved_mono) (by exact fun x hx => ⟨hΓ hx.1, hx.2⟩) (h o))⟩
    | succ w iw =>
      intro T Γ' hΓ hT hU hi
      obtain ⟨j, hj⟩ := hT 0
      exact .inr ⟨j, hj, fun o => iw (fun d => T (d + 1)) _ (fun x hx => hΓ hx.1) (fun d => hT _) (shift hU) hi⟩

theorem settleable_iff_exists_splitOnRoute {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (n : ℕ) (Γ : Set X) : Settleable R t A n Γ ↔ ∃ τ : Tree ι O Unit, τ.Within A n ∧
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t τ S := by
  simp only [← leaves_resolved_iff, ← withinFrom_unit, exists_tree_iff, settleable_iff_get, exists_const]

open Classical in
theorem not_settleable_indicators {X : Type} {n : ℕ} {S : Finset X} (h : n + 1 < S.card) :
    ¬ Settleable Eq (fun (p : X → Bool) x => p x) (Set.range fun a x => decide (x = a)) n (S : Set X) := by
  rw [settleable_iff_get]
  have key (T : Finset X) (hT : 1 < T.card) : (T : Set X) ∉ mentionSome (Eq : X → X → Prop) := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hT
    exact hab ((hy a ha).trans (hy b hb).symm)
  induction n generalizing S with
  | zero => exact key S h
  | succ n ih =>
    rintro (h0 | ⟨_, ⟨a, rfl⟩, h1⟩)
    · exact key S (by omega) h0
    · refine ih (S := S.erase a) (by have := Finset.pred_card_le_card_erase (s := S) (a := a); omega)
        (Go.anti (fun _ _ => resolved_mono) ?_ (h1 «false»))
      intro x hx
      simpa [cell, and_comm] using hx

theorem settleable_one_iff (J : Set (Fin 3)) :
    Settleable Examples.DuplicatedCase.R Examples.DuplicatedCase.t J 1 Set.univ ↔ 2 ∈ J := by
  rw [settleable_iff_get]
  constructor
  · have key (S : Set (Fin 4)) (a b : Fin 4) (ha : a ∈ S) (hb : b ∈ S)
        (hab : Examples.DuplicatedCase.c a ≠ Examples.DuplicatedCase.c b) :
        S ∉ mentionSome Examples.DuplicatedCase.R := fun ⟨_, h⟩ => hab ((h a ha).trans (h b hb).symm)
    rintro (h | ⟨i, hi, h⟩)
    · exact (key _ 0 1 trivial trivial (by decide) h).elim
    · fin_cases i
      · exact (key (cell Examples.DuplicatedCase.t Set.univ 0 0) 1 2 ⟨trivial, by decide⟩ ⟨trivial, by decide⟩ (by decide) (h 0)).elim
      · exact (key (cell Examples.DuplicatedCase.t Set.univ 1 0) 0 2 ⟨trivial, by decide⟩ ⟨trivial, by decide⟩ (by decide) (h 0)).elim
      · exact hi
  · refine fun h => .inr ⟨2, h, fun o => ⟨Examples.DuplicatedCase.c o, ?_⟩⟩
    rintro x ⟨-, rfl⟩
    rfl

open Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests in
theorem shared_polarity :
    let H : Set Case2 := {c | c.2.2.1 = c.2.2.2}
    let t : Bool → Case2 → Bool × Bool := fun i c => if i then (xor c.1 c.2.1, false) else inst2 () c
    let Q : Case2 → Prop → Prop := fun c p => p ↔ c ∈ H
    Settleable R2 t {false} 1 H ∧ inst2 () '' H = Set.univ ∧ (∀ n, ¬ Settleable Q t {false} n Set.univ) ∧
      Settleable Q t Set.univ 2 Set.univ ∧ ∀ c, c ∈ H ↔ xor c.1 c.2.1 = xor (inst2 () c).1 (inst2 () c).2 := by
  intro H t Q
  have key : ∀ c : Case2, c ∈ H ↔ xor c.1 c.2.1 = xor (inst2 () c).1 (inst2 () c).2 := by
    simp only [H, Set.mem_ofPred_eq]; decide
  simp only [settleable_iff_get]
  refine ⟨.inr ⟨false, rfl, fun o => ⟨xor o.1 o.2, ?_⟩⟩, ?_, fun n h => ?_,
    .inr ⟨false, trivial, fun o => .inr ⟨true, trivial, fun p => ⟨p.1 = xor o.1 o.2, ?_⟩⟩⟩, key⟩
  · rintro c ⟨hc, rfl⟩
    exact ((key c).1 hc).symm
  · exact Set.eq_univ_of_forall fun o => ⟨(o.1, o.2, false, false), rfl, by simp [inst2]⟩
  · refine not_get_of_inseparable (Δ := {(false, false, false, false), (false, true, false, true)})
      (Set.insert_nonempty ..) ?_ ?_ n (h.anti (fun _ _ => resolved_mono) (Set.subset_univ _))
    · rintro _ rfl x (rfl | rfl) x' (rfl | rfl) <;> rfl
    · rintro ⟨p, hp⟩
      have h1 := hp _ (.inl rfl)
      have h2 := hp _ (.inr rfl)
      simp [Q, H] at h1 h2
      exact h2 h1
  · rintro c ⟨⟨-, rfl⟩, rfl⟩
    exact (key c).symm

end procedures

/-! ## Tests that disturb -/
section disturbing
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Withdrawal.Ledgers.EntryLedger (Fut)

theorem lasting_partIssue {X E : Type} {eff : E → X → X} {A : Type} (f : X → A) :
    lasting eff (partIssue f) = partIssue fun x w => f (after eff w x) := lasting_part eff f

theorem mem_lasting_partIssue_iff {X E : Type} {eff : E → X → X} {A : Type} {f : X → A} {S : Set X}
    (hS : S.Nonempty) :
    S ∈ lasting eff (partIssue f) ↔ ∀ x ∈ S, ∀ y ∈ S, Fut (fun z e => eff e z) f Set.univ x y := by
  have : Nonempty A := hS.elim fun x _ => ⟨f x⟩
  rw [lasting_part, resolved_iff_alike]
  exact forall₂_congr fun x _ => forall₂_congr fun y _ => funext_iff.trans ⟨fun h u _ => h u, fun h u => h u fun _ _ => trivial⟩

theorem Model.exists_lasting_partIssue_length_le {X E Y : Type} {M : Model X E Y} {F : Set X} {A : Type} {f : X → A}
    (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
      Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x')) :
    ∃ w : List E, (w.length : ℕ∞) ≤ F.encard * F.encard * (F.encard * F.encard) ∧
      M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) := by
  lift F to Finset X using hF
  obtain ⟨w, hl, hw⟩ := exists_list_parted (D := M) (f := f) hcl fun x hx y hy =>
    exists_parted ((h x hx y hy).imp fun v hv e u => hv e u fun _ _ => trivial)
  refine ⟨w, ?_, parted_settles hw⟩
  rw [Set.encard_coe_eq_coe_finsetCard]
  have h2 : F.card.choose 2 ≤ F.card * F.card := by
    rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h3 : F.card - 1 ≤ F.card * F.card := (Nat.sub_le _ _).trans (Nat.le_mul_self _)
  exact_mod_cast hl.trans (Nat.mul_le_mul h3 h2)

theorem Model.exists_lasting_partIssue_iff_pairs {X E Y : Type} {M : Model X E Y} {F : Set X} {A : Type} {f : X → A}
    (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) :
    (∃ t, M.SettlesPresent F (lasting M.effect (partIssue f)) t) ↔
      ∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
        Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x') := by
  constructor
  · rintro ⟨t, ht⟩ x hx y hy
    refine ⟨M.asks t x, fun hr u _ => ?_⟩
    obtain ⟨h1, h2⟩ := same_course M hr
    have := lasting_present_iff.1 ht x hx y hy h1 u
    rwa [← h2] at this
  · exact fun h => (exists_lasting_partIssue_length_le hF hcl h).imp' _ fun _ h => h.2

theorem exists_forgetting_class_iff {S A O : Type} [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  have := Fintype.ofFinite S
  let D : Model S A Unit := ⟨fun _ _ => (), act⟩
  have silent (w : List A) (s s' : S) : said D w s = said D w s' :=
    List.ext_getElem (by rw [said_length, said_length]) fun _ _ _ => rfl
  obtain ⟨w, hl, hw⟩ := exists_list_parted (D := D) (f := f) (F := Finset.univ) (fun _ _ _ => Finset.mem_univ _)
    fun s _ s' _ => exists_parted ((h s s').imp fun v hv _ u => by
      simpa only [Model.final, after, List.foldl_append] using hv u)
  refine ⟨w, hl.trans ?_, fun s s' u => ?_⟩
  · rw [Finset.card_univ, Nat.card_eq_fintype_card, Nat.choose_two_right]
    calc (Fintype.card S - 1) * (Fintype.card S * (Fintype.card S - 1) / 2)
        ≤ (Fintype.card S * Fintype.card S) * (Fintype.card S * Fintype.card S) :=
          Nat.mul_le_mul ((Nat.sub_le _ _).trans (Nat.le_mul_self _))
            ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      _ = Fintype.card S ^ 4 := by ring
  · simpa only [whole, Model.final, after, List.foldl_append] using
      congrArg Prod.snd (congrFun (hw s (Finset.mem_univ _) s' (Finset.mem_univ _) (silent w s s')) u)

theorem Covered.not_preserved : ¬ Preserved Covered.model.effect (partIssue Covered.shown) := fun h => by
  -- uncovering two covered bits
  have h1 := h (some false) {(true, true, true), (true, false, true)}
    ⟨false, by rintro _ (rfl | rfl) <;> rfl⟩
  have := resolved_iff_alike.1 h1 _ ⟨_, .inl rfl, rfl⟩ _ ⟨_, .inr rfl, rfl⟩
  exact absurd this (by decide)

open Cascade.Organization.Occupancy.LosingLinks Cascade.Reference

theorem imposes_of_lasting {I ε : Type} [Preorder I] {st : ε → I} {key : ε → Key} {move : ε → Prop → ℕ → ℕ}
    {loses : ε → Prop} {B : Set ℕ} {t : Tree ε Prop} {j : I} {X ℓ b : ℕ}
    (ht : (probing st key move loses).SettlesPresent (family I B) (lasting (probing st key move loses).effect
      (partIssue fun x => (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b)) t)
    {x : Links I × ℕ} (hx : x ∈ family I B) (hc : ¬ x.1.org.atoms.constituent X b) {e : ε} (he : loses e)
    (hr : let y := (probing st key move loses).final ((probing st key move loses).asks t x ++ [e]) x
      (inEffect y.1.org (y.1.on j)).holds (.reaches X ℓ) b) :
    ∃ e' ∈ (probing st key move loses).asks t x, st e' ≤ st e := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := course_of_shadow (cut_shadow (key := key) (move := move) (loses := loses) (st e)) t x hn
  have hm : cut (st e) x ∈ family I B :=
    ⟨hx.1, fun _ _ h _ ha => ⟨hx.2.1 h ha.1, fun h' => ha.2 (h.trans h')⟩, hx.2.2⟩
  have same := lasting_present_iff.1 ht x hx _ hm h1.symm [e]
  rw [h2, h3] at same
  rw [final_app] at hr
  have hr' := (iff_of_eq same).1 hr
  generalize hz : (probing st key move loses).final ((probing st key move loses).asks t x) x = z at hr'
  have hoff : ((probing st key move loses).effect e (cut (st e) z)).1.on j = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun a ha => (ha.2 he).2 le_rfl
  change (inEffect z.1.org (((probing st key move loses).effect e (cut (st e) z)).1.on j)).holds (.reaches X ℓ) b at hr'
  rw [hoff] at hr'
  exact hc ((org_kept _ x b X).1 (hz ▸ unlinked.1 hr'))

theorem lasting_of_all {I ε : Type} {st : ε → I} {key : ε → Key} [Preorder I] {w : List ε} (hw : ∀ e, e ∈ w)
    {X ℓ b : ℕ} {e₀ : ε} (h₀ : key e₀ = .reaches X ℓ) :
    (losing st key).SettlesPresent (family I {b}) (lasting (losing st key).effect
      (partIssue fun x => (inEffect x.1.org (x.1.on (st e₀))).holds (.reaches X ℓ) b)) (preset (w ++ [e₀])) := by
  rw [lasting_present_iff]
  intro x hx y hy h u
  have hr := (List.cons.inj ((said_app_iff _).1 h).2).1
  rw [links_left, links_left] at hr
  change (inEffect x.1.org _).holds (key e₀) x.2 = (inEffect y.1.org _).holds (key e₀) y.2 at hr
  rw [h₀, hx.2.2, hy.2.2] at hr
  rw [asks_list, asks_list, ← final_app, ← final_app, links_left, links_left]
  have all (z : Links I × ℕ) : {a | a ∈ z.1.on (st e₀) ∧ ∀ e ∈ w ++ [e₀] ++ u, a ∈ z.1.on (st e)} =
      {a | a ∈ z.1.on (st e₀) ∧ ∀ e ∈ w, a ∈ z.1.on (st e)} :=
    Set.ext fun a => and_congr_right fun _ => ⟨fun h e _ => h e (by simp [hw e]), fun h e _ => h e (hw e)⟩
  change (inEffect x.1.org {a | a ∈ x.1.on (st e₀) ∧ ∀ e ∈ w ++ [e₀] ++ u, a ∈ x.1.on (st e)}).holds _ _ =
    (inEffect y.1.org {a | a ∈ y.1.on (st e₀) ∧ ∀ e ∈ w ++ [e₀] ++ u, a ∈ y.1.on (st e)}).holds _ _
  rw [all, all]
  exact hr

end disturbing

end B3.R
