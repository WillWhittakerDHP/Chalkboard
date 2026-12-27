import Lists
import Tools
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

/-!
# The sample, re-proved from the acts-first theory (part 1: adapters, one act, grounds, counting)

`type_of% @T` is the statement of the original `T`, taken literally from the corpus; the proof term never mentions `T`.
Each adapter says which act an original definition is.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace B1
open Acts
open Inquiry.Resolution (Issue mentionSome partIssue)
open Cascade.Observation (Resolves)
open Cascade.Inquiry.Schema.Bridge
open Cascade.Choice.Transversal (Sufficient jointCell confusedPairs separatedPairs)
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Model Tree preset)

variable {W X Y M A B C O P ι : Type}

/-! ## Adapters -/

theorem issue_eq : Issue X = Set (Set X) := rfl
theorem mention_eq (R : X → Y → Prop) : mentionSome R = answers (reply R) := Set.ext fun _ => mem_answers_reply.symm
theorem part_eq (f : X → A) : partIssue f = told f := Set.ext fun _ => mem_answers_reply.symm
theorem graph_eq (f : X → A) : (mentionSome fun x a => f x = a) = told f := mention_eq _

theorem resolves_iff {Γ : Set M} {o : M → O} {q : M → A} : Resolves Γ o q ↔ Shows (rel fun m c => o m = c) () Γ q := by
  simp only [Shows, reads_rel]
  exact ⟨fun h c x hx y hy a b => h x hx y hy (a.trans b.symm), fun h x hx y hy e => h _ x hx y hy e rfl⟩

/-- `AllResolve` is what one relational act shows; that the act may be blocked is not in it. -/
theorem allResolve_iff {Adm : W → Prop} {P : W → O → Prop} {ans : W → A} :
    Rel.AllResolve Adm P ans ↔ Shows (rel P) () {w | Adm w} ans := by
  simp only [Shows, reads_rel]
  constructor
  · exact fun h o x hx y hy a b => h o _ _ ⟨x, hx, rfl, a⟩ ⟨y, hy, rfl, b⟩
  · rintro h o _ _ ⟨x, hx, rfl, a⟩ ⟨y, hy, rfl, b⟩; exact h o x hx y hy a b

/-- `Dom` is where the act is open, `Fld` the readings met with a given answer, `Selection` a way of performing it. -/
theorem dom_eq (Adm : W → Prop) (P : W → O → Prop) :
    Rel.Dom Adm P = standing (rel P) {w | Adm w} Set.univ := by
  ext w
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨o, h⟩ ⟨⟩ _; exact ⟨o, reads_rel.2 h⟩
  · intro h; obtain ⟨o, h⟩ := h () trivial; exact ⟨o, reads_rel.1 h⟩
theorem fld_iff (Adm : W → Prop) (P : W → O → Prop) (ans : W → A) (a : A) (o : O) :
    Rel.Fld Adm P ans a o ↔ (post (rel P) () o {w | Adm w ∧ ans w = a}).Nonempty := by
  constructor
  · rintro ⟨w, h, h', p⟩; exact ⟨w, w, ⟨h, h'⟩, p, rfl⟩
  · rintro ⟨_, w, ⟨h, h'⟩, p, -⟩; exact ⟨w, h, h', p⟩
theorem selection_iff (Adm : W → Prop) (P : W → O → Prop) (obs : W → O) :
    Rel.Selection Adm P obs ↔ ∀ w ∈ Rel.Dom Adm P, Reads (rel P) () w (obs w) := by
  simp only [reads_rel]
  exact ⟨fun h w hw => h w hw.1 hw.2, fun h w a b => h w ⟨a, b⟩⟩

theorem sufficient_iff {I : Issue X} {t : ι → X → O} {J : Set ι} {Γ : Set X} : Sufficient I t J Γ ↔ Enough t J Γ I :=
  forall₂_congr fun x _ => by rw [post_joint]; rfl

theorem sufficient_told {t : ι → X → O} {J : Set ι} {Γ : Set X} (q : X → A) :
    Sufficient (partIssue q) t J Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := by
  rw [sufficient_iff, part_eq, enough_told_iff, shows_joint_iff]

theorem obstruction_iff {I : Issue X} {S : Set X} : Cascade.Inquiry.Issues.MentionSome.IsObstruction I S ↔ Minimal (· ∈ Iᶜ) S := by
  rw [Set.minimal_iff_forall_ssubset]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => not_not.symm
theorem obs_eq (I : Issue X) (Γ : Set X) : Cascade.Inquiry.RestrictionFutures.Obs I Γ = least Iᶜ Γ :=
  Set.ext fun _ => and_congr_right fun _ => obstruction_iff
theorem complete_iff {I : Issue X} {Γ : Set X} : Cascade.Inquiry.RestrictionFutures.ObsComplete I Γ ↔ Founded I Γ :=
  forall₃_congr fun _ _ _ => exists_congr fun _ => and_congr_right fun _ => obstruction_iff

/-- A premise is an act: asserting `p` is blocked where `prem p` fails. -/
abbrev claim (prem : P → M → Prop) : Act M P Unit := reply fun m p => prem p m
theorem fam_eq (base : Set M) (prem : P → M → Prop) (S : Set P) :
    Cascade.Support.fam base prem S = standing (claim prem) base S :=
  Set.ext fun m => and_congr_right fun _ => forall₂_congr fun _ _ =>
    ⟨fun h => ⟨(), m, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
theorem excludes_iff {I : Issue M} (hI : Down I) {base : Set M} (hb : Founded I base) (prem : P → M → Prop) (S : Set P) :
    Cascade.Support.Excludes (Cascade.Inquiry.RestrictionFutures.Obs I base)
      (Cascade.Support.Resolution.ObstructionCatalogue.obsPrem prem) (fun _ => ()) Set.univ S ↔
        Cascade.Support.fam base prem S ∈ I := by
  rw [fam_eq, standing_mem_iff hI _ hb, ← obs_eq]
  refine ⟨fun h O hO => ?_, fun h O hO _ => ?_⟩
  · by_contra hn
    push Not at hn
    exact h O ⟨hO, fun p hp => open_reply.1 (hn p hp)⟩ trivial
  · obtain ⟨p, hp, hn⟩ := h O hO.1
    exact hn (open_reply.2 (hO.2 p hp))

/-! ## What one act tells -/

theorem mentionSome_graph : type_of% @Cascade.Inquiry.Issues.MentionSome.mentionSome_graph := fun q => rfl
theorem mentionSome_down : type_of% @Cascade.Inquiry.Issues.MentionSome.mentionSome_down := by
  intro M A R s t h hs
  rw [mention_eq] at hs ⊢; exact answers_down _ h hs

theorem resolves_iff_cells_partIssue : type_of% @Cascade.Inquiry.Issues.MentionSome.resolves_iff_cells_partIssue := by
  intro W A O _ q o Γ
  rw [resolves_iff, shows_iff_post (rel_still _), part_eq]
  refine forall_congr' fun c => ?_
  convert Iff.rfl using 2
  ext x; rw [(rel_still _).mem_post, reads_rel]; rfl

theorem allResolve_iff_partIssue : type_of% @Rel.allResolve_iff_partIssue := by
  intro W O A Adm P ans _
  rw [allResolve_iff, shows_iff_post (rel_still _), part_eq]
  refine forall_congr' fun o => ?_
  convert Iff.rfl using 2
  ext x; rw [(rel_still _).mem_post, reads_rel]; rfl

theorem allResolve_iff_resolves_of_exact : type_of% @Rel.allResolve_iff_resolves_of_exact := by
  intro W O A Adm P ans obs h h'
  rw [allResolve_iff, resolves_iff]
  simp only [Shows, reads_rel]
  exact ⟨fun k o x hx y hy a b => k o x hx y hy (a ▸ h x hx) (b ▸ h y hy),
    fun k o x hx y hy a b => k o x hx y hy (h' x hx o a).symm (h' y hy o b).symm⟩

theorem allResolve_withSilence_iff : type_of% @Rel.allResolve_withSilence_iff := by
  intro W O A Adm P ans
  have h := shows_noticing (T := rel P) (e := ()) (Γ := {w | Adm w}) (q := ans)
  simp only [reads_rel] at h
  rw [allResolve_iff, allResolve_iff]
  refine Iff.trans ?_ (h.trans (and_congr_right fun _ => ?_))
  · refine forall_congr' fun o => forall₄_congr fun x _ y _ => ?_
    have (x : W) : Reads (rel (Rel.withSilence P)) () x o ↔ Reads (noticing (rel P)) () x o := by
      cases o with
      | none => exact ⟨fun ⟨x', a, b⟩ => ⟨x', fun o ho => a o (reads_rel.1 ho), b⟩,
          fun ⟨x', a, b⟩ => ⟨x', fun o ho => a o (reads_rel.2 ho), b⟩⟩
      | some o => exact Iff.rfl
    rw [this, this]
  · exact ⟨fun k x hx y hy _ => k x hx.1 y hy.1 hx.2 hy.2, fun k x hx y hy a b => k x ⟨hx, a⟩ y ⟨hy, b⟩ rfl⟩

theorem resolves_iff_inqImp : type_of% @Cascade.Inquiry.Issues.PartitionDecomposition.resolves_iff_inqImp := by
  intro W A O _ q o Γ
  rw [resolves_iff]
  simp only [Shows, reads_rel, Cascade.Inquiry.Issues.PartitionDecomposition.inqImp, part_eq, Set.mem_ofPred_eq]
  constructor
  · intro h t ht hm
    obtain ⟨c, hc⟩ := mem_answers_reply.1 hm
    exact mem_told.2 fun x hx y hy => h c x (ht hx) y (ht hy) (hc x hx) (hc y hy)
  · intro h c x hx y hy a b
    refine mem_told.1 (h {x, y} (Set.pair_subset hx hy) (mem_answers_reply.2 ⟨c, ?_⟩)) x (by simp) y (by simp)
    rintro z (rfl | rfl) <;> assumption

/-- First the reading of `s`, then the outcome of `P`. -/
theorem beside_iff {Γ : Set M} {s : M → B} {P : M → C → Prop} {q : M → A} :
    Rel.AllResolve (· ∈ Γ) (Residual.beside s P) q ↔ ∀ b, Rel.AllResolve (· ∈ Cascade.Inquiry.Schema.OutcomeCells.cell Γ s b) P q := by
  simp only [allResolve_iff]
  have h := shows_next (T' := rel P) (rel_still fun m b => s m = b) (e := ()) (e' := ()) (Γ := Γ) (q := q)
  refine Iff.trans ?_ (h.trans (forall_congr' fun b => ?_))
  · simp only [Shows, reads_next (rel_still _), reads_rel]; rfl
  · have : post (rel fun m b => s m = b) () b Γ = {w | w ∈ Cascade.Inquiry.Schema.OutcomeCells.cell Γ s b} := by
      ext x; rw [(rel_still _).mem_post, reads_rel]; rfl
    rw [this]

theorem pair_beside {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔ Rel.AllResolve (· ∈ Γ) (Residual.beside s (Residual.graph o)) q := by
  rw [resolves_iff, allResolve_iff]
  simp only [Shows, reads_rel, Prod.ext_iff]
  rfl

theorem resolves_pair_iff_allResolve_cells : type_of% @Residual.resolves_pair_iff_allResolve_cells := by
  intro M B C A Γ s q o
  rw [pair_beside, beside_iff]

theorem allResolve_iff_resolves_pair : type_of% @Residual.allResolve_iff_resolves_pair := by
  intro M B C A Γ s q o h
  rw [allResolve_iff, resolves_iff]
  simp only [Shows, reads_rel, Prod.ext_iff]
  exact ⟨fun k c x hx y hy a b => k c.2 x hx y hy a.2 b.2,
    fun k c x hx y hy a b => k (s x, c) x hx y hy ⟨rfl, a⟩ ⟨h y hy x hx rfl, b⟩⟩

theorem needed_iff_cells : type_of% @Residual.needed_iff_cells := by
  intro M B C A Γ s q o
  rw [Residual.Needed, pair_beside, beside_iff, and_comm]
  refine and_congr_right fun _ => ?_
  rw [← not_forall, not_iff_not]
  exact ⟨fun h b x hx y hy => h x hx.1 y hy.1, fun h x hx y hy e => h (s y) x ⟨hx, e⟩ y ⟨hy, rfl⟩ e⟩

theorem rneeded_graph_iff : type_of% @Residual.rneeded_graph_iff := by
  intro M B C A Γ s q o
  exact and_congr_right fun _ => pair_beside.symm

theorem no_confused_iff_cells : type_of% @Cascade.Inquiry.Issues.ResidualPairs.no_confused_iff_cells := by
  intro M A B _ Γ s q
  rw [← resolves_iff_cells_partIssue q s Γ]
  exact ⟨fun h x hx y hy e => by_contra fun hn => h x y ⟨hx, hy, e, hn⟩, fun h x y ⟨hx, hy, e, hn⟩ => hn (h x hx y hy e)⟩

/-! ## Sets of tests -/

theorem sufficient_partIssue_iff : type_of% @Cascade.Choice.Transversal.sufficient_partIssue_iff := by
  intro X ι O t J Γ A _ q
  exact sufficient_told q

theorem maximal_insufficient_eq_agree : type_of% @Cascade.Choice.Describability.maximal_insufficient_eq_agree := by
  intro X ι O t Γ A q M hM
  have h := hM.prop
  simp only [Set.mem_ofPred_eq, sufficient_told] at h
  push Not at h
  obtain ⟨x, hx, y, hy, hne, h⟩ := h
  refine ⟨x, hx, y, hy, hne, (show M ⊆ _ from fun i hi => h i hi).antisymm (hM.le_of_ge ?_ fun i hi => h i hi)⟩
  simp only [Set.mem_ofPred_eq, sufficient_told]
  exact fun k => let ⟨i, hi, hn⟩ := k x hx y hy hne; hn hi

theorem isUpperSet_iff_exists_sufficient_tests :
    type_of% @Cascade.Choice.Transversal.isUpperSet_iff_exists_sufficient_tests := by
  intro ι F
  simp only [sufficient_told]
  constructor
  · intro hF
    refine ⟨{K // K ∉ F} × Bool, Set ι × Prop, Prod.snd, fun i x => (x.1.1, i ∉ x.1.1 ∧ x.2 = true), Set.ext fun J => ?_⟩
    constructor
    · rintro hJ ⟨⟨K, hK⟩, b⟩ - ⟨⟨K', hK'⟩, b'⟩ - hb
      by_cases e : K = K'
      · subst e
        obtain ⟨i, hi, hn⟩ := Set.not_subset.1 fun h => hK (hF h hJ)
        exact ⟨i, hi, fun h => by cases b <;> cases b' <;> simp_all⟩
      · obtain ⟨i, hi⟩ : J.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hK (hF (Set.empty_subset K) (h ▸ hJ))
        exact ⟨i, hi, fun h => e (congrArg Prod.fst h)⟩
    · intro h
      by_contra hJ
      obtain ⟨i, hi, hn⟩ := h (⟨J, hJ⟩, true) trivial (⟨J, hJ⟩, false) trivial (by simp)
      exact hn (by simp [hi])
  · rintro ⟨X, O, q, t, rfl⟩ J K h hJ x hx y hy hne
    exact (hJ x hx y hy hne).imp fun i hi => ⟨h hi.1, hi.2⟩

theorem isUpperSet_iff_exists_sufficient : type_of% @Cascade.Choice.Transversal.isUpperSet_iff_exists_sufficient := by
  intro ι F
  rw [isUpperSet_iff_exists_sufficient_tests]
  simp only [sufficient_told]
  constructor
  · rintro ⟨X, O, q, t, rfl⟩
    refine ⟨X, Option O, q, fun i x => i.elim none fun i => some (t i x), Set.ext fun J => ?_⟩
    refine forall₄_congr fun x _ y _ => imp_congr_right fun _ => ?_
    simp
  · rintro ⟨X, O, q, t, rfl⟩
    refine isUpperSet_iff_exists_sufficient_tests.1 ?_ |>.imp fun _ h => by simpa only [sufficient_told] using h
    intro J K h hJ x hx y hy hne
    refine (hJ x hx y hy hne).imp fun i hi => ⟨hi.1.imp id fun h' => Set.image_mono h h', hi.2⟩

theorem onlyTogether_not_describable : type_of% @Cascade.Choice.Describability.onlyTogether_not_describable := by
  have hs (J : Set Bool) : Sufficient (partIssue id) Cascade.Choice.Describability.onlyTogether {J} Set.univ ↔
      ∀ i, i ∈ J := by
    rw [sufficient_told]
    constructor
    · intro h
      obtain ⟨_, rfl, hn⟩ := h true trivial false trivial (by simp)
      by_contra hJ
      exact hn (by simp only [Cascade.Choice.Describability.onlyTogether, ite_eq_right hJ])
    · intro h x _ y _ hne
      exact ⟨J, rfl, by simpa only [Cascade.Choice.Describability.onlyTogether, ite_eq_left h, id] using hne⟩
  refine ⟨fun J K hJK x y h => ?_, hs, ?_⟩
  · by_cases hJ : ∀ i, i ∈ J
    · simpa only [Cascade.Choice.Describability.onlyTogether, ite_eq_left hJ, ite_eq_left fun i => hJK (hJ i)] using h
    · simp only [Cascade.Choice.Describability.onlyTogether, ite_eq_right hJ]
  · rintro ⟨E, -, hE⟩
    have dull (i : Bool) (S : Set Bool) : ¬ Cascade.Choice.Transversal.Breaks
        (Cascade.Choice.Transversal.ExactConverses.single Cascade.Choice.Describability.onlyTogether) i S := by
      rintro ⟨x, -, y, -, h⟩
      have hi : ¬ ∀ j, j ∈ ({i} : Set Bool) := fun h => by cases i <;> simp at h
      exact h (by simp only [Cascade.Choice.Transversal.ExactConverses.single,
        Cascade.Choice.Describability.onlyTogether, ite_eq_right hi])
    have h1 := (hE Set.univ).1 ((hs _).2 fun _ => trivial)
    have h2 := (hs ∅).1 ((hE ∅).2 fun S hS => let ⟨i, _, hi⟩ := h1 S hS; (dull i S hi).elim)
    exact h2 true

theorem sufficient_isNone_iff_cover : type_of% @Cascade.Choice.Transversal.sufficient_isNone_iff_cover := by
  intro U ι S J
  rw [sufficient_told]
  constructor
  · intro h u
    obtain ⟨j, hj, hn⟩ := h (some u) trivial none trivial (by simp)
    exact ⟨j, hj, by_contra fun hu => hn (by simp [hu])⟩
  · rintro h (_ | u) - (_ | v) - hne
    · exact (hne rfl).elim
    · exact (h v).imp fun j hj => ⟨hj.1, by simp [hj.2]⟩
    · exact (h u).imp fun j hj => ⟨hj.1, by simp [hj.2]⟩
    · exact (hne rfl).elim

theorem sufficient_iff_confusedPairs : type_of% @Cascade.Choice.Transversal.sufficient_iff_confusedPairs := by
  classical
  intro X A ι O _ q t J Γ
  have sep {O : Type} (f : X → O) (x y : X) : s(x, y) ∈ separatedPairs f ↔ f x ≠ f y := by simp [separatedPairs]
  have mem (x y : X) : s(x, y) ∈ confusedPairs q Γ ↔ (x ∈ Γ ∧ y ∈ Γ) ∧ q x ≠ q y :=
    Finset.mem_filter.trans (and_congr Finset.mk_mem_sym2_iff (sep q x y))
  rw [sufficient_told]
  constructor
  · intro h z
    induction z with | _ x y =>
    intro hz
    rw [mem] at hz
    simpa only [sep] using h x hz.1.1 y hz.1.2 hz.2
  · intro h x hx y hy hne
    simpa only [sep] using h s(x, y) ((mem x y).2 ⟨⟨hx, hy⟩, hne⟩)

theorem greedy_iff {α ι : Type} (S : ι → Set α) (l : List ι) :
    ∀ P, Cascade.Choice.Transversal.Greedy S P l ↔ Tools.Greedy S P l := by
  induction l with
  | nil => exact fun _ => Iff.rfl
  | cons i l ih => exact fun P => and_congr_right fun _ => and_congr_right fun _ => ih _

theorem length_le_of_sufficient : type_of% @Cascade.Choice.Transversal.Greedy.length_le_of_sufficient := by
  intro X A ι O _ q t Γ l hl B hB
  exact ((greedy_iff _ _ _).1 hl).length_le ((sufficient_iff_confusedPairs q t B Γ).1 hB)

theorem exists_sufficient_append : type_of% @Cascade.Choice.Transversal.Greedy.exists_sufficient_append := by
  intro X A ι O _ q t Γ l hl J hJ
  obtain ⟨l', hg, hc⟩ := ((greedy_iff _ _ _).1 hl).exists_append fun z hz =>
    ((sufficient_iff_confusedPairs q t J Γ).1 hJ z hz).imp fun _ h => h.2
  exact ⟨l', (greedy_iff _ _ _).2 hg, (sufficient_iff_confusedPairs q t _ Γ).2 hc⟩

theorem sufficient_records_iff : type_of% @Cascade.Choice.Transversal.sufficient_records_iff := by
  intro ι κ _ _ _ R Q J
  open Cascade.Records.Determination in
  have hP (w : (ι → Bool) → ℚ) : Reliability.P w Q = ∑ ω, w ω * qv Q ω :=
    Finset.sum_congr rfl fun ω _ => by rw [qv]; split_ifs <;> simp
  open Cascade.Records.Determination in
  have hr (w : (ι → Bool) → ℚ) (S : Finset ι) : record w S = Tools.marg w S := by
    funext v
    simp only [record, recordLaw, LinearMap.pi_apply, LinearMap.sum_apply, Tools.marg]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change _ = if res S ω = v then _ else _
    split_ifs <;> rfl
  have h := Tools.marginals_iff (Cascade.Records.Determination.qv Q) R (J : Set κ)
  rw [sufficient_told]
  refine Iff.trans ?_ h
  simp only [hP, hr]
  constructor
  · intro k μ ν hμ hν hm
    by_contra hn
    obtain ⟨j, hj, h'⟩ := k μ hμ ν hν hn
    exact h' (by rw [hm j hj])
  · intro k μ hμ ν hν hn
    by_contra hc
    push Not at hc
    exact hn (k μ ν hμ hν fun j hj => eq_of_heq (Sigma.mk.inj (hc j hj)).2)

/-! ## Smallest unsettled parts, and grounds as acts -/

theorem graph_obsBase_iff : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.graph_obsBase_iff := by
  intro M B _ q base O
  rw [graph_eq, obs_eq, least_told]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨x, y, hx, hy, h⟩, fun ⟨x, y, hx, hy, h⟩ => ⟨x, hx, y, hy, h⟩⟩

theorem graph_obsExcludes_iff : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.graph_obsExcludes_iff := by
  intro M B P _ q base prem S
  rw [graph_eq, excludes_iff (answers_down _) (founded_told q base), mem_told]

theorem graph_obs_eq_pair : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.graph_obs_eq_pair := by
  intro M B P _ q base prem S
  have h : Cascade.Support.Excludes (Cascade.Inquiry.RestrictionFutures.Delta q base)
      (Cascade.Support.Resolution.ObstructionCatalogue.pairPrem prem) (fun _ => ()) Set.univ S ↔
        Cascade.Support.fam base prem S ∈ mentionSome fun m b => q m = b := by
    rw [graph_eq, mem_told]
    constructor
    · exact fun h x hx y hy => by_contra fun hn => h (x, y) ⟨⟨hx.1, hy.1, hn⟩, fun p hp => ⟨hx.2 p hp, hy.2 p hp⟩⟩ trivial
    · exact fun h z hz _ => hz.1.2.2 (h _ ⟨hz.1.1, fun p hp => (hz.2 p hp).1⟩ _ ⟨hz.1.2.1, fun p hp => (hz.2 p hp).2⟩)
  refine ⟨?_, h⟩
  rw [h, graph_eq, excludes_iff (answers_down _) (founded_told q base)]

theorem pExcludes_iff_forall_obs :
    type_of% @Cascade.Support.Resolution.Examples.PairObstructions.pExcludes_iff_forall_obs := by
  intro ι β γ D f J
  constructor
  · intro h c hc
    have : Nonempty γ := ⟨f c⟩
    rw [graph_obsExcludes_iff]
    intro x hx y hy
    by_contra hn
    exact h (x, y) ⟨⟨hx.1, hy.1, hn⟩, fun i hi => (hx.2 i hi).trans (hy.2 i hi).symm⟩ trivial
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hn⟩, hi⟩ _
    have : Nonempty γ := ⟨f x⟩
    exact hn ((graph_obsExcludes_iff f D _ J).1 (h y hy) x ⟨hx, hi⟩ y ⟨hy, fun _ _ => rfl⟩)

theorem resolves_iff_hits : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.resolves_iff_hits := by
  intro M A P R base prem hb S
  rw [complete_iff] at hb
  rw [fam_eq, standing_mem_iff (mention_eq R ▸ answers_down _) _ hb]
  simp only [open_reply, ← obs_eq]
  push Not
  exact ⟨fun h O hO ho => let ⟨p, hp, m, hm, hn⟩ := h O ⟨hO, ho⟩; ⟨m, hm, p, hp, hn⟩,
    fun h O hO => let ⟨m, hm, p, hp, hn⟩ := h O hO.1 hO.2; ⟨p, hp, m, hm, hn⟩⟩

theorem perResponse_eq_obstruction :
    type_of% @Cascade.Support.Resolution.ObstructionCatalogue.perResponse_eq_obstruction := by
  intro M A P R base prem hb C
  ext S
  refine and_congr_right fun hS => Iff.trans ?_ ((resolves_iff_hits R base prem hb S).trans ?_)
  · refine exists_congr fun a => ⟨fun h m hm => ?_, fun h m hm hn => ?_⟩
    · by_contra hn
      obtain ⟨p, hp, hp'⟩ := h m hm.1 hn
      exact hp'.2 (hm.2 p hp)
    · by_contra hv
      exact hn (h m ⟨hm, fun p hp => by_contra fun hc => hv ⟨p, hp, hS hp, hc⟩⟩)
  · constructor
    · intro h O hO
      obtain ⟨m, hm, p, hp, hn⟩ := h O hO.1 hO.2
      exact ⟨p, hp, Set.mem_iUnion₂.2 ⟨m, hm, hS hp, hn⟩⟩
    · intro h O hO ho
      obtain ⟨p, hp, hm⟩ := h O ⟨hO, ho⟩
      obtain ⟨m, hm, -, hn⟩ := Set.mem_iUnion₂.1 hm
      exact ⟨m, hm, p, hp, hn⟩

theorem restrictions_decided_iff : type_of% @Cascade.Family.Hull.ResponseSets.restrictions_decided_iff := by
  intro M A R Γ
  constructor
  · intro h
    by_contra hn
    rw [not_or, ← ne_eq, ← Set.nonempty_iff_ne_empty] at hn
    obtain ⟨a, m, hm, ha⟩ := hn.2
    exact hn.1 ((h {m} (Set.singleton_subset_iff.2 hm) ⟨m, rfl⟩).1 ⟨a, by rintro _ rfl; exact ha⟩)
  · rintro (h | h) Δ hΔ ⟨m, hm⟩
    · exact iff_of_true (h.imp fun a ha x hx => ha (hΔ hx)) h
    · have no (a : A) : ¬ R m a := fun ha => (h ▸ (⟨m, hΔ hm, ha⟩ : a ∈ Organization.Incidence.exImg R Γ) : a ∈ (∅ : Set A))
      exact iff_of_false (fun ⟨a, ha⟩ => no a (ha m hm)) fun ⟨a, ha⟩ => no a (ha (hΔ hm))

theorem allBut_kWitnessed_iff : type_of% @Cascade.Inquiry.Issues.ObstructionBreaking.allBut_kWitnessed_iff := by
  intro n k
  have h (Γ : Set (Fin n)) : Γ ∈ mentionSome Cascade.Inquiry.Issues.ObstructionBreaking.AllBut ↔ Γ ≠ Set.univ := by
    rw [mention_eq, mem_answers_reply, Set.ne_univ_iff_exists_notMem]
    exact exists_congr fun y => ⟨fun h hy => h y hy rfl, fun hy x hx e => hy (e ▸ hx)⟩
  simp only [Cascade.Inquiry.Issues.ObstructionBreaking.KWitnessed, h]
  constructor
  · intro hk
    by_contra hn
    refine hk Set.univ (fun T _ hT e => hn ?_) rfl
    rw [e, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hT
    exact_mod_cast hT
  · rintro hk Γ hΓ rfl
    exact hΓ Set.univ subset_rfl (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast hk) rfl

theorem insert_criterion_needs_new :
    type_of% @Cascade.Inquiry.RestrictionFutures.Limits.AddedSituation.insert_criterion_needs_new := by
  refine ⟨by rw [Set.insert_eq_of_mem (Set.mem_univ _)]; exact fun _ => Iff.rfl, fun h => ?_⟩
  have := (h {false} (Set.subset_univ _)).1 (by rw [part_eq, mem_told]; rintro _ rfl _ rfl; rfl)
  rw [part_eq, mem_told] at this
  exact absurd (this true (by simp) false (by simp)) (by decide)

theorem hull_does_not_update : type_of% @Cascade.Family.Hull.Limits.Restriction.hull_does_not_update := by
  have hF : ({{false}, {true}} : Set (Set Bool)) \ {{true}} = {{false}} := by
    ext S
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, by rw [h]; simp⟩⟩
  have hG : ({∅, Set.univ} : Set (Set Bool)) \ {{true}} = {∅, Set.univ} := by
    refine Set.sdiff_singleton_eq_self ?_
    rintro (h | h)
    · exact (Set.singleton_ne_empty _) h
    · exact absurd (h ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)
  have e1 : Cascade.Family.hull ({∅, Set.univ} : Set (Set Bool)) = (OrderDual.toDual ∅, Set.univ) := by
    simp [Cascade.Family.hull]
  refine ⟨{{false}, {true}}, {∅, Set.univ}, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    refine Prod.ext (Set.ext fun b => ?_) (Set.ext fun b => ?_) <;> cases b <;> simp [Cascade.Family.hull]
  · rw [hF]; exact ⟨false, by rintro _ rfl; rfl⟩
  · rw [hG]; rintro ⟨a, ha⟩; exact ha ∅ (.inl rfl)
  · rw [hF, hG, e1]
    intro h
    have := congrArg Prod.snd h
    simp only [Cascade.Family.hull, Set.sUnion_singleton] at this
    exact absurd (this ▸ Set.mem_univ true : true ∈ ({false} : Set Bool)) (by simp)

end B1
