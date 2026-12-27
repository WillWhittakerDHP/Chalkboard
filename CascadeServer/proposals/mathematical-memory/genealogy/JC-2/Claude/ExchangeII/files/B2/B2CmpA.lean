import B2Change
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

/-! # Comparison, part A: the sample items about telling apart, restated with the original definitions and proved from
stage 1.  Nothing here belongs to the theory. -/
namespace RivalCompare
open Rival
open Inquiry.Resolution Cascade.Inquiry.Schema.Bridge Cascade.Choice.Transversal Cascade.Inquiry.Schema.OutcomeCells
open Cascade.Observation (Resolves)
open Cascade.Inquiry.Schema.Bridge.Residual (graph beside Needed RNeeded)

/-! ## Adapters -/
section
variable {W A B O ι : Type}

theorem mem_part [Nonempty A] {f : W → A} {Γ : Set W} : Γ ∈ partIssue f ↔ Quiet Γ (seen f) := quiet_iff_const.symm
theorem mem_part' {f : W → A} {Γ : Set W} (h : Γ.Nonempty) : Γ ∈ partIssue f ↔ Quiet Γ (seen f) :=
  have : Nonempty A := h.elim fun x _ => ⟨f x⟩; mem_part
theorem some_graph (q : W → A) : (mentionSome fun m a => q m = a) = partIssue q := rfl
theorem resolves_eq {Γ : Set W} {o : W → O} {q : W → A} : Resolves Γ o q ↔ Meets Γ (seen o) (seen q) :=
  forall₄_congr fun _ _ _ _ => not_imp_not.symm
theorem all_eq {Adm : W → Prop} {P : W → O → Prop} {q : W → A} :
    Rel.AllResolve Adm P q ↔ Meets {w | Adm w} (heard P) (seen q) := by
  constructor
  · exact fun h x hx y hy d o a b => d (h o _ _ ⟨x, hx, rfl, a⟩ ⟨y, hy, rfl, b⟩)
  · rintro h o _ _ ⟨x, hx, rfl, a⟩ ⟨y, hy, rfl, b⟩; exact by_contra fun d => h x hx y hy d o a b
theorem suff_eq {q : W → A} {t : ι → W → O} {J : Set ι} {Γ : Set W} :
    Sufficient (partIssue q) t J Γ ↔ Meets Γ (anyOf (fun i => seen (t i)) J) (seen q) := by
  constructor
  · intro h x hx y hy d
    by_contra n
    refine (mem_part' (Γ := jointCell t J Γ x) ⟨x, hx, fun _ _ => rfl⟩).1 (h x hx) x ⟨hx, fun _ _ => rfl⟩ y ⟨hy, fun i hi => ?_⟩ d
    by_contra e; exact n ⟨i, hi, Ne.symm e⟩
  · intro h x hx
    refine (mem_part' (Γ := jointCell t J Γ x) ⟨x, hx, fun _ _ => rfl⟩).2 fun y hy z hz d => ?_
    obtain ⟨i, hi, e⟩ := h y hy.1 z hz.1 d
    exact e ((hy.2 i hi).trans (hz.2 i hi).symm)
end

/-! ## Readings -/

theorem mentionSome_graph : ∀ {M A : Type} (q : M → A), (mentionSome fun m a => q m = a) = partIssue q :=
  fun q => some_graph q

theorem resolves_iff_cells_partIssue : ∀ {W A O : Type} [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W),
    Resolves Γ o q ↔ ∀ c : O, Γ ∩ o ⁻¹' {c} ∈ partIssue q :=
  fun _ _ _ => resolves_eq.trans (meets_seen_iff.trans (forall_congr' fun _ => mem_part.symm))

theorem allResolve_iff_partIssue : ∀ {W O A : Type} {Adm : W → Prop} {P : W → O → Prop} {ans : W → A} [Nonempty A],
    Rel.AllResolve Adm P ans ↔ ∀ o : O, {w | Adm w ∧ P w o} ∈ partIssue ans :=
  all_eq.trans (meets_heard_iff.trans (forall_congr' fun _ => mem_part.symm))

theorem allResolve_iff_resolves_of_exact : ∀ {W O A : Type} (Adm : W → Prop) (P : W → O → Prop) (ans : W → A)
    (obs : W → O), (∀ w, Adm w → P w (obs w)) → (∀ w, Adm w → ∀ o, P w o → o = obs w) →
      (Rel.AllResolve Adm P ans ↔ Resolves {w | Adm w} obs ans) := by
  intro W O A Adm P ans obs h1 h2
  refine all_eq.trans ((meets_congr fun x hx y hy => ?_).trans resolves_eq.symm)
  constructor
  · exact fun h e => h (obs x) (h1 x hx) (e ▸ h1 y hy)
  · exact fun h o a b => h ((h2 x hx o a).symm.trans (h2 y hy o b))

theorem resolves_iff_inqImp : ∀ {W A O : Type} [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W),
    Resolves Γ o q ↔ Γ ∈ Cascade.Inquiry.Issues.PartitionDecomposition.inqImp (partIssue o) (partIssue q) := by
  intro W A O _ q o Γ
  refine resolves_eq.trans ((meets_iff_quiet (fun _ h => h rfl) fun _ _ h => Ne.symm h).trans ?_)
  refine forall₂_congr fun Δ _ => ?_
  rcases Δ.eq_empty_or_nonempty with rfl | h
  · exact iff_of_true (fun _ _ h => h.elim) fun _ => mem_part.2 fun _ h => h.elim
  · rw [mem_part' h, mem_part' h]; rfl

theorem no_confused_iff_cells : ∀ {M A B : Type} [Nonempty A] (Γ : Set M) (s : M → B) (q : M → A),
    (∀ x y, ¬ Cascade.Family.Expansion.Refinement.Confused Γ s q x y) ↔ ∀ b, Γ ∩ s ⁻¹' {b} ∈ partIssue q := by
  intro M A B _ Γ s q
  refine Iff.trans ?_ (meets_seen_iff.trans (forall_congr' fun _ => mem_part.symm))
  exact ⟨fun h x hx y hy d e => h x y ⟨hx, hy, e, d⟩, fun h x y k => h x k.1 y k.2.1 k.2.2.2 k.2.2.1⟩

theorem allResolve_iff_resolves_pair : ∀ {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C},
    Resolves Γ (fun _ => ()) s →
      (Rel.AllResolve (fun x => x ∈ Γ) (graph o) q ↔ Resolves Γ (fun m => (s m, o m)) q) := by
  intro M B C A Γ s q o h
  rw [all_eq, resolves_eq, meets_seen_pair, meets_pool_iff]
  change Meets Γ (heard fun w c => o w = c) _ ↔ _
  rw [heard_graph]
  exact forall₄_congr fun x hx y hy => by simp [seen, h x hx y hy rfl]

theorem resolves_pair_iff_allResolve_cells : ∀ {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C},
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ b, Rel.AllResolve (fun x => x ∈ cell Γ s b) (graph o) q := by
  intro M B C A Γ s q o
  rw [resolves_eq, meets_seen_pair, meets_pool_seen_iff, ← heard_graph o]
  exact forall_congr' fun b => all_eq.symm

theorem needed_iff_cells : ∀ {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C},
    Needed Γ s q o ↔ (∀ b, Rel.AllResolve (fun x => x ∈ cell Γ s b) (graph o) q) ∧ ∃ b, ¬ Resolves (cell Γ s b) s q := by
  intro M B C A Γ s q o
  rw [Needed, resolves_pair_iff_allResolve_cells, and_comm]
  refine and_congr_right fun _ => ?_
  rw [← not_forall]
  refine not_congr (resolves_eq.trans (meets_seen_iff.trans (forall_congr' fun b => ?_)))
  rw [resolves_eq]
  exact ⟨fun h x hx y hy d => (h x hx y hy d).elim, fun h x hx y hy d => h x hx y hy d (hx.2.trans hy.2.symm)⟩

theorem rneeded_graph_iff : ∀ {M B C A : Type} {Γ : Set M} {s : M → B} {q : M → A} {o : M → C},
    RNeeded Γ s q (graph o) ↔ Needed Γ s q o := by
  intro M B C A Γ s q o
  refine and_congr_right fun _ => ?_
  rw [all_eq, resolves_eq, meets_seen_pair, ← heard_graph o, ← heard_beside]; rfl

theorem allResolve_withSilence_iff : ∀ {W O A : Type} {Adm : W → Prop} {P : W → O → Prop} {ans : W → A},
    Rel.AllResolve Adm (Rel.withSilence P) ans ↔
      Rel.AllResolve Adm P ans ∧ Resolves {w | Adm w ∧ ∀ o, ¬ P w o} (fun _ => ()) ans := by
  intro W O A Adm P ans
  rw [all_eq, all_eq, resolves_eq]
  change Meets _ (heard fun w (c : Option O) => c.elim (∀ o, ¬ P w o) (P w)) _ ↔ _
  rw [heard_silence]
  constructor
  · exact fun h => ⟨fun x hx y hy d => (h x hx y hy d).1, fun x hx y hy d => ((h x hx.1 y hy.1 d).2 ⟨hx.2, hy.2⟩).elim⟩
  · exact fun h x hx y hy d => ⟨h.1 x hx y hy d, fun k => h.2 x ⟨hx, k.1⟩ y ⟨hy, k.2⟩ d rfl⟩

/-! ## Choosing sources -/

theorem sufficient_partIssue_iff : ∀ {X ι O : Type} {t : ι → X → O} {J : Set ι} {Γ : Set X} {A : Type} [Nonempty A]
    (q : X → A), Sufficient (partIssue q) t J Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y :=
  fun _ => suff_eq

theorem maximal_insufficient_eq_agree : ∀ {X ι O : Type} {t : ι → X → O} {Γ : Set X} {A : Type} {q : X → A} {M : Set ι},
    Maximal (fun x => x ∉ {J | Sufficient (partIssue q) t J Γ}) M →
      ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ M = {i | t i x = t i y} := by
  intro X ι O t Γ A q M h
  have e : (fun x => x ∉ {J | Sufficient (partIssue q) t J Γ}) =
      fun J => ¬ Meets Γ (anyOf (fun i => seen (t i)) J) (seen q) := funext fun J => propext (not_congr suff_eq)
  rw [e] at h
  obtain ⟨x, hx, y, hy, d, k⟩ := maximal_blind h
  exact ⟨x, hx, y, hy, d, k.trans (Set.ext fun i => not_not)⟩

theorem isUpperSet_iff_exists_sufficient_tests : ∀ {ι : Type} {F : Set (Set ι)}, IsUpperSet F ↔
    ∃ (X : Type) (O : Type) (q : X → Bool) (t : ι → X → O), F = {B | Sufficient (partIssue q) t B Set.univ} := by
  intro ι F
  rw [upper_iff]
  simp only [Set.ext_iff]
  exact exists₂_congr fun X O => exists₂_congr fun q t => forall_congr' fun B => iff_congr Iff.rfl suff_eq.symm

theorem isUpperSet_iff_exists_sufficient : ∀ {ι : Type} {F : Set (Set ι)}, IsUpperSet F ↔
    ∃ (X : Type) (O : Type) (q : X → Bool) (t : Option ι → X → O),
      F = {B | Sufficient (partIssue q) t ({none} ∪ some '' B) Set.univ} := by
  intro ι F
  constructor
  · intro h
    obtain ⟨X, O, q, t, k⟩ := (upper_iff F).1 h
    refine ⟨X, Option O, q, fun i x => i.map fun i => t i x, Set.ext fun B => (k B).trans (Iff.trans ?_ suff_eq.symm)⟩
    refine meets_congr fun x _ y _ => ?_
    simp [anyOf, seen]
  · rintro ⟨X, O, q, t, rfl⟩ B C hBC (hB : Sufficient _ _ _ _)
    change Sufficient _ _ _ _
    rw [suff_eq] at hB ⊢
    exact fun x hx y hy d => (hB x hx y hy d).imp fun i k => ⟨Set.union_subset_union_right _ (Set.image_mono hBC) k.1, k.2⟩

theorem sufficient_isNone_iff_cover : ∀ {U ι : Type} (S : ι → Set U) (B : Set ι),
    Sufficient (partIssue Option.isNone) (fun j x => ∃ u, x = some u ∧ u ∈ S j) B Set.univ ↔ ∀ u, ∃ j ∈ B, u ∈ S j :=
  fun S B => suff_eq.trans (nowhere_iff_cover S B)

theorem onlyTogether_not_describable : type_of% @Cascade.Choice.Describability.onlyTogether_not_describable := by
  have hs : ∀ J : Set Bool, Sufficient (partIssue id) Cascade.Choice.Describability.onlyTogether {J} Set.univ ↔
      ∀ i, i ∈ J := by
    intro J
    rw [suff_eq]
    constructor
    · intro h
      obtain ⟨i, rfl, k⟩ := h true trivial false trivial (by simp [seen])
      by_contra n
      exact k (by simp only [Cascade.Choice.Describability.onlyTogether, ite_eq_right n])
    · exact fun h x _ y _ d => ⟨J, rfl, by simpa only [seen, Cascade.Choice.Describability.onlyTogether, ite_eq_left h, id] using d⟩
  refine ⟨?_, hs, ?_⟩
  · intro J K hJK x y h
    unfold Cascade.Choice.Describability.onlyTogether at h ⊢
    by_cases c : ∀ i, i ∈ J
    · rw [ite_eq_left fun i => hJK (c i), ite_eq_left fun i => hJK (c i)] at h; rw [h]
    · rw [ite_eq_right c, ite_eq_right c]
  · rintro ⟨E, -, h⟩
    have h1 := (h Set.univ).1 ((hs _).2 fun i => trivial)
    have no : ∀ i : Bool, ¬ ∀ j, j ∈ ({i} : Set Bool) := fun i k => by have := k !i; simp at this
    have h2 : E = ∅ := Set.eq_empty_iff_forall_notMem.2 fun S hS => by
      obtain ⟨i, -, x, -, y, -, e⟩ := h1 S hS
      exact e (by simp only [Cascade.Choice.Transversal.ExactConverses.single,
        Cascade.Choice.Describability.onlyTogether, ite_eq_right (no i)])
    exact no true ((hs _).1 ((h {true}).2 (by simp [h2])))

/-! ## Greedy choice -/
section
variable {X A ι O : Type}

theorem mem_sep {f : X → O} {x y : X} : s(x, y) ∈ separatedPairs f ↔ seen f x y := by
  simp [separatedPairs, seen]
theorem mem_conf {q : X → A} {Γ : Finset X} {x y : X} : s(x, y) ∈ confusedPairs q Γ ↔ x ∈ Γ ∧ y ∈ Γ ∧ seen q x y := by
  simp [confusedPairs, mem_sep, and_assoc]
theorem cover_eq {q : X → A} {t : ι → X → O} {J : Set ι} {Γ : Finset X} : Sufficient (partIssue q) t J ↑Γ ↔
    ∀ z ∈ confusedPairs q Γ, ∃ i ∈ J, z ∈ separatedPairs (t i) := by
  rw [suff_eq]
  constructor
  · intro h z
    induction z using Sym2.ind with
    | _ x y => intro hz; have hz := mem_conf.1 hz; simpa only [mem_sep, anyOf] using h x hz.1 y hz.2.1 hz.2.2
  · intro h x hx y hy d
    have := h _ (mem_conf.2 ⟨hx, hy, d⟩); simpa only [mem_sep, anyOf] using this
theorem greedy_eq {α : Type} {C : ι → Set α} {l : List ι} : ∀ {P : Finset α}, 
    Cascade.Choice.Transversal.Greedy C P l ↔ Rival.Greedy C P l := by
  induction l with
  | nil => exact Iff.rfl
  | cons i l ih => exact and_congr_right fun _ => and_congr_right fun _ => ih
end

theorem sufficient_iff_confusedPairs : ∀ {X A ι O : Type} [Nonempty A] (q : X → A) (t : ι → X → O) (J : Set ι)
    (Γ : Finset X), Sufficient (partIssue q) t J ↑Γ ↔ ∀ z ∈ confusedPairs q Γ, ∃ i ∈ J, z ∈ separatedPairs (t i) :=
  fun _ _ _ _ => cover_eq

theorem greedy_exists_sufficient_append : ∀ {X A ι O : Type} [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X}
    {l : List ι}, Cascade.Choice.Transversal.Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l →
    ∀ {J : Set ι}, Sufficient (partIssue q) t J ↑Γ →
      ∃ l', Cascade.Choice.Transversal.Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) (l ++ l') ∧
        Sufficient (partIssue q) t {i | i ∈ l ++ l'} ↑Γ := by
  intro X A ι O _ q t Γ l h J hJ
  obtain ⟨l', a, b⟩ := (greedy_eq.1 h).extend fun z hz => (cover_eq.1 hJ z hz).imp fun _ k => k.2
  exact ⟨l', greedy_eq.2 a, cover_eq.2 b⟩

theorem greedy_length_le_of_sufficient : ∀ {X A ι O : Type} [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X}
    {l : List ι}, Cascade.Choice.Transversal.Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l →
    ∀ {B : Finset ι}, Sufficient (partIssue q) t ↑B ↑Γ →
      (l.length : ℝ) ≤ (1 + Real.log (confusedPairs q Γ).card) * B.card :=
  fun h _ hB => (greedy_eq.1 h).length_le fun z hz => cover_eq.1 hB z hz

/-! ## Weighted situations -/
section
open Cascade.Records.Determination
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def setE : (ι → Bool) ≃ Finset ι where
  toFun ω := Finset.univ.filter fun i => ω i = true
  invFun S := ind S
  left_inv ω := by ext i; simp [ind]
  right_inv S := by ext i; simp [ind]

theorem record_apply (w : (ι → Bool) → ℚ) (R : Finset ι) (v : R → Bool) :
    record w R v = ∑ ω, if res R ω = v then w ω else 0 := by
  simp only [record, recordLaw, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

theorem share_eq (w : (ι → Bool) → ℚ) (R V : Finset ι) : share (fun U => w (ind U)) R V =
    if V ⊆ R then record w R (fun i => ind V i) else 0 := by
  unfold share
  split_ifs with h
  · rw [record_apply, ← Equiv.sum_comp setE.symm]
    refine Finset.sum_congr rfl fun U _ => ?_
    change _ = if res R (ind U) = _ then w (ind U) else 0
    refine if_congr ?_ rfl rfl
    simp only [Finset.ext_iff, Finset.mem_inter, funext_iff, res, ind, Subtype.forall, decide_eq_decide]
    refine forall_congr' fun i => ⟨fun k hi => by rw [← k]; simp [hi], fun k => ?_⟩
    by_cases hi : i ∈ R
    · simp [hi, k hi]
    · simp only [hi, and_false, false_iff]; exact fun c => hi (h c)
  · exact Finset.sum_eq_zero fun U _ => ite_eq_right fun e => h (by rw [← e]; exact Finset.inter_subset_right)

theorem record_iff (w w' : (ι → Bool) → ℚ) (R : Finset ι) : record w R = record w' R ↔
    share (fun U => w (ind U)) R = share (fun U => w' (ind U)) R := by
  constructor
  · intro h; funext V; rw [share_eq, share_eq, h]
  · intro h; funext v
    have := congrFun h (Finset.univ.filter fun i => ∃ hi : i ∈ R, v ⟨i, hi⟩ = true)
    rw [share_eq, share_eq, ite_eq_left (by intro i; simp only [Finset.mem_filter]; rintro ⟨_, k, _⟩; exact k),
      ite_eq_left (by intro i; simp only [Finset.mem_filter]; rintro ⟨_, k, _⟩; exact k)] at this
    convert this using 2 <;> · ext i; simp [ind]
end

theorem sufficient_records_iff : type_of% @Cascade.Choice.Transversal.sufficient_records_iff := by
  open Cascade.Records.Determination in
  intro ι κ _ _ _ R Q J
  refine suff_eq.trans (Iff.trans ?_ ((shares_meet_iff R (fun S => qv Q (ind S)) ↑J).trans Iff.rfl))
  have hP : ∀ w : (ι → Bool) → ℚ, Reliability.P w Q = ∑ U, w (ind U) * qv Q (ind U) := by
    intro w
    rw [Reliability.P, ← Equiv.sum_comp (setE (ι := ι)).symm]
    refine Finset.sum_congr rfl fun U _ => ?_
    change (if Q (ind U) = true then w (ind U) else 0) = _
    unfold qv; split_ifs <;> simp
  have hd : ∀ w w', seen (fun w => Reliability.P w Q) w w' ↔
      seen (fun w : Finset ι → ℚ => ∑ U, w U * qv Q (ind U)) (fun U => w (ind U)) (fun U => w' (ind U)) := by
    intro w w'; simp only [seen, hP]
  have ht : ∀ w w', anyOf (fun j => seen fun w => (⟨R j, record w (R j)⟩ : (R : Finset ι) × ((R → Bool) → ℚ))) ↑J w w' ↔
      anyOf (fun j => seen fun w => share w (R j)) ↑J (fun U => w (ind U)) (fun U => w' (ind U)) := by
    intro w w'
    refine exists_congr fun j => and_congr_right fun _ => not_congr ?_
    rw [← record_iff]; simp
  constructor
  · intro h w hw w' hw' d
    have e : ∀ w : Finset ι → ℚ, (fun U => (fun ω => w (setE ω)) (ind U)) = w :=
      fun w => funext fun U => congrArg w (setE.right_inv U)
    have := h (fun ω => w (setE ω)) (fun _ => hw _) (fun ω => w' (setE ω)) (fun _ => hw' _)
    rw [hd, ht, e, e] at this; exact this d
  · intro h w hw w' hw' d
    exact (ht _ _).2 (h _ (fun _ => hw _) _ (fun _ => hw' _) ((hd _ _).1 d))

/-! ## A client: two situations told apart by adding one already there -/

theorem insert_criterion_needs_new : Cascade.Withdrawal.SameFuture (partIssue id) Set.univ (insert true Set.univ) ∧
    ¬ ∀ T ⊆ (Set.univ : Set Bool), T ∈ partIssue id ↔ insert true T ∈ partIssue id := by
  refine ⟨fun E => by rw [Set.insert_eq_of_mem (Set.mem_univ _)], fun h => ?_⟩
  have := mem_part.1 ((h {false} (Set.subset_univ _)).1 (mem_part.2 ?_)) true (by simp) false (by simp)
  · exact this (by simp [seen])
  · rintro x rfl y rfl; exact fun d => d rfl

/-- What the choice of an outcome (`Selection`, `Dom`) comes to here: two situations with outcomes are surely told apart iff
every choice of outcomes tells them apart. -/
theorem heard_iff_selections {W O : Type} {Adm : W → Prop} {P : W → O → Prop} {x y : W} (hx : x ∈ Rel.Dom Adm P)
    (hy : y ∈ Rel.Dom Adm P) (ne : x ≠ y) : heard P x y ↔ ∀ obs, Rel.Selection Adm P obs → seen obs x y := by
  classical
  constructor
  · intro h obs k e; exact h _ (k x hx.1 hx.2) (e ▸ k y hy.1 hy.2)
  · intro h o a b
    have : Nonempty O := ⟨o⟩
    refine h (fun w => if w = x ∨ w = y then o else Classical.epsilon (P w)) (fun w _ k => ?_) (by simp)
    by_cases c : w = x ∨ w = y
    · simp only [c, ite_true]; rcases c with rfl | rfl <;> assumption
    · simp only [c, ite_false]; exact Classical.epsilon_spec k

end RivalCompare
