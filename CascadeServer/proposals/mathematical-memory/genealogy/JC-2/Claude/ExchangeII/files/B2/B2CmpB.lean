import B2CmpA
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

/-! # Comparison, part B: the sample items about tests that change what they test, from stage 1. -/
namespace RivalCompare
open Rival
open Inquiry.Resolution Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Withdrawal.Ledgers.EntryLedger (Fut)

/-! ## Adapters -/
section
variable {X E Y A : Type}

theorem after_eq (M : Sys X E Y) (w : List E) : ∀ x, after M.act w x = M.go w x := by
  induction w with
  | nil => exact fun _ => rfl
  | cons e w ih => exact fun x => ih _

theorem mem_lasting (M : Sys X E Y) {f : X → A} {S : Set X} (h : S.Nonempty ∨ Nonempty A) :
    S ∈ lasting M.act (partIssue f) ↔ Quiet S (M.Later (seen f)) := by
  have : Nonempty A := h.elim (fun ⟨x, _⟩ => ⟨f x⟩) id
  constructor
  · rintro h x hx y hy ⟨w, d⟩
    refine mem_part.1 (h w) _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ?_
    simpa only [after_eq] using d
  · intro h w
    refine mem_part.2 ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ d
    exact h x hx y hy ⟨w, by simpa only [after_eq] using d⟩

theorem fut_eq (M : Sys X E Y) (f : X → A) (x y : X) :
    Fut (fun z e => M.act e z) f Set.univ x y ↔ ¬ M.Later (seen f) x y := by
  simp only [Sys.Later, not_exists, seen, not_not, ← after_eq]
  exact forall_congr' fun w => ⟨fun h => h fun _ _ => trivial, fun h _ => h⟩

def sys (M : Model X E Y) : Sys X E Y := ⟨M.read, M.effect⟩
def toPlan : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree E Y A → Plan E Y A
  | .done a => .ret a
  | .ask e k => .ask e fun y => toPlan (k y)
def ofPlan : Plan E Y A → Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree E Y A
  | .ret a => .done a
  | .ask e k => .ask e fun y => ofPlan (k y)
theorem to_of (p : Plan E Y A) : toPlan (ofPlan p) = p := by
  induction p with
  | ret a => rfl
  | ask e k ih => exact congrArg _ (funext ih)

theorem run_eq (M : Model X E Y) (t : Tree E Y) : ∀ x, M.run t x = (sys M).log (toPlan t) x := by
  induction t with
  | done _ => exact fun _ => rfl
  | ask e k ih => exact fun x => congrArg (List.cons _) (ih _ _)
theorem asks_eq (M : Model X E Y) (t : Tree E Y) : ∀ x, M.asks t x = (sys M).route (toPlan t) x := by
  induction t with
  | done _ => exact fun _ => rfl
  | ask e k ih => exact fun x => congrArg (List.cons _) (ih _ _)
theorem final_eq (M : Model X E Y) (w : List E) (x : X) : M.final w x = (sys M).go w x := after_eq (sys M) w x
theorem preset_eq (w : List E) : toPlan (preset w : Tree E Y) = Plan.fixed w := by
  induction w with
  | nil => rfl
  | cons e w ih => exact congrArg _ (funext fun _ => ih)
theorem run_preset (M : Model X E Y) (w : List E) (x : X) : M.run (preset w) x = (sys M).out w x := by
  rw [run_eq, preset_eq]; exact (Sys.fixed_eq w x).1

theorem present_eq (M : Model X E Y) {F : Set X} {f : X → A} {t : Tree E Y} :
    M.SettlesPresent F (lasting M.effect (partIssue f)) t ↔ (sys M).Settles F ((sys M).Later (seen f)) (toPlan t) := by
  have hc : ∀ x y, y ∈ M.presentCell F t x ↔ ∃ z ∈ F, (sys M).log (toPlan t) z = (sys M).log (toPlan t) x ∧
      (sys M).fin (toPlan t) z = y := by
    intro x y
    simp only [Model.presentCell, final_eq, asks_eq, run_eq, ← Sys.fin_eq_go, Set.mem_image]
    exact exists_congr fun z => and_assoc
  constructor
  · intro h x hx y hy l
    have hm := (hc x _).2 ⟨x, hx, rfl, rfl⟩
    exact (mem_lasting (sys M) (.inl ⟨_, hm⟩)).1 (h x hx) _ hm _ ((hc x _).2 ⟨y, hy, l.symm, rfl⟩)
  · intro h x hx
    refine (mem_lasting (sys M) (.inl ⟨_, (hc x _).2 ⟨x, hx, rfl, rfl⟩⟩)).2 fun u hu v hv => ?_
    obtain ⟨a, ha, la, rfl⟩ := (hc x _).1 hu
    obtain ⟨b, hb, lb, rfl⟩ := (hc x _).1 hv
    exact h a ha b hb (la.trans lb.symm)
end

/-! ## Present and future -/

theorem lasting_partIssue : ∀ {X E : Type} {eff : E → X → X} {A : Type} (f : X → A),
    lasting eff (partIssue f) = partIssue fun x w => f (after eff w x) := by
  intro X E eff A f
  let M : Sys X E Unit := ⟨fun _ _ => (), eff⟩
  rcases isEmpty_or_nonempty A with hA | hA
  · ext S
    exact ⟨fun h => (h []).elim fun a _ => hA.elim a, fun ⟨a, _⟩ => hA.elim (a [])⟩
  · ext S
    refine (mem_lasting M (.inr hA)).trans (Iff.trans ?_ mem_part.symm)
    refine forall₄_congr fun x _ y _ => not_congr ?_
    simp only [Sys.Later, seen, ne_eq, funext_iff, not_forall, ← after_eq]; rfl

theorem mem_lasting_partIssue_iff : ∀ {X E : Type} {eff : E → X → X} {A : Type} {f : X → A} {S : Set X},
    S.Nonempty → (S ∈ lasting eff (partIssue f) ↔ ∀ x ∈ S, ∀ y ∈ S, Fut (fun z e => eff e z) f Set.univ x y) := by
  intro X E eff A f S hS
  let M : Sys X E Unit := ⟨fun _ _ => (), eff⟩
  exact (mem_lasting M (.inl hS)).trans (forall₄_congr fun x _ y _ => (fut_eq M f x y).symm)

theorem pair_eq {X E Y A : Type} (M : Model X E Y) (f : X → A) (x y : X) (v : List E) :
    (M.run (preset v) x = M.run (preset v) y → Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v y)) ↔
      ((sys M).out v x = (sys M).out v y → ¬ (sys M).Later (seen f) ((sys M).go v x) ((sys M).go v y)) := by
  rw [run_preset, run_preset, final_eq, final_eq]; exact imp_congr_right fun _ => fut_eq (sys M) f _ _

theorem exists_lasting_partIssue_iff_pairs : ∀ {X E Y : Type} {M : Model X E Y} {F : Set X} {A : Type} {f : X → A},
    F.Finite → (∀ e, ∀ x ∈ F, M.effect e x ∈ F) →
      ((∃ t, M.SettlesPresent F (lasting M.effect (partIssue f)) t) ↔ ∀ x ∈ F, ∀ x' ∈ F, ∃ v,
        M.run (preset v) x = M.run (preset v) x' →
          Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x')) := by
  intro X E Y M F A f hF hc
  simp only [pair_eq, present_eq]
  rw [← Sys.plan_iff_pairs (M := sys M) hF hc (Sys.later_kept _)]
  exact ⟨fun ⟨t, h⟩ => ⟨_, h⟩, fun ⟨p, h⟩ => ⟨ofPlan p, by rwa [to_of]⟩⟩

theorem exists_lasting_partIssue_length_le : ∀ {X E Y : Type} {M : Model X E Y} {F : Set X} {A : Type} {f : X → A},
    F.Finite → (∀ e, ∀ x ∈ F, M.effect e x ∈ F) →
      (∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
          Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x')) →
        ∃ w : List E, (w.length : ℕ∞) ≤ F.encard * F.encard * (F.encard * F.encard) ∧
          M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) := by
  intro X E Y M F A f hF hc h
  simp only [pair_eq] at h
  obtain ⟨w, hl, hw⟩ := Sys.list_of_pairs (M := sys M) hF hc (Sys.later_kept _) h
  refine ⟨w, ?_, by rw [present_eq, preset_eq]; exact Sys.settles_fixed.2 hw⟩
  rw [← hF.cast_ncard_eq]; exact_mod_cast hl

theorem exists_forgetting_class_iff : ∀ {S A O : Type} [Finite S] (act : A → S → S) (f : S → O),
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ (s s' : S) (u : List A), f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s' : S, ∃ w : List A, ∀ u : List A, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  intro S A O _ act f
  let M : Sys S A Unit := ⟨fun _ _ => (), act⟩
  have e : ∀ w s s', (∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ¬ M.Later (seen f) (M.go w s) (M.go w s') := by
    intro w s s'
    have hw : ∀ u z, after act (w ++ u) z = after M.act u (after M.act w z) := fun u z => List.foldl_append
    simp only [Sys.Later, not_exists, seen, not_not, ← after_eq, hw]
  simp only [e]; exact forget_iff act f

theorem covered_not_preserved : ¬ Preserved Covered.model.effect (partIssue Covered.shown) := by
  intro h
  have k := mem_part.1 (h (some true) {(true, true, false), (false, true, false)}
    (mem_part.2 (by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp [seen, Covered.shown])))
  exact k _ ⟨_, .inl rfl, rfl⟩ _ ⟨_, .inr rfl, rfl⟩ (by simp [seen, Covered.shown, Covered.model])

/-! ## A client: links lost under test -/
section
open Cascade.Organization.Occupancy.LosingLinks Cascade.Reference
variable {I ε : Type}

theorem no_links {O : Cascade.Org} {X ℓ b : ℕ} (h : (inEffect O ∅).holds (Key.reaches X ℓ) b) : O.atoms.constituent X b := by
  obtain ⟨hX, y, a, h1, h2, h3, k, -, w⟩ := h
  refine ⟨hX, y, ?_, h1, h2⟩
  cases w with
  | nil => exact h3
  | snoc _ e =>
    have e : _ ∈ Finset.toList _ := e
    have := Finset.mem_toList.1 e
    simp at this
    exact absurd this (List.not_mem_nil)

/-- Situations alike except that no link is in effect at or below `s` run alike under tests at other states. -/
theorem mask [Preorder I] (st : ε → I) (key : ε → Key) (move : ε → Prop → ℕ → ℕ) (loses : ε → Prop) (s : I) (O : Cascade.Org)
    {A : Type} (p : Plan ε Prop A) : ∀ (on on' : I → Set (Fin O.n × Fin O.n)) (b : ℕ),
    (∀ i, ¬ i ≤ s → on' i = on i) → (∀ i, i ≤ s → on' i = ∅) →
    (∀ e ∈ (sys (probing st key move loses)).route p (⟨O, on⟩, b), ¬ st e ≤ s) →
    (sys (probing st key move loses)).log p (⟨O, on⟩, b) = (sys (probing st key move loses)).log p (⟨O, on'⟩, b) ∧
    ∃ (r r' : I → Set (Fin O.n × Fin O.n)) (c : ℕ), (sys (probing st key move loses)).fin p (⟨O, on⟩, b) = (⟨O, r⟩, c) ∧
      (sys (probing st key move loses)).fin p (⟨O, on'⟩, b) = (⟨O, r'⟩, c) ∧ ∀ i, i ≤ s → r' i = ∅ := by
  induction p with
  | ret a => exact fun on on' b _ h _ => ⟨rfl, on, on', b, rfl, rfl, h⟩
  | ask e k ih =>
    intro on on' b h1 h2 h3
    have he : on' (st e) = on (st e) := h1 _ (h3 e (by simp [Sys.route]))
    have hr : (sys (probing st key move loses)).read e (⟨O, on'⟩, b) = (sys (probing st key move loses)).read e (⟨O, on⟩, b) := by
      simp only [sys, probing, he]
    have ha : (sys (probing st key move loses)).act e (⟨O, on'⟩, b) = (⟨O, fun i => on' i ∩ {a | loses e → a ∈ on (st e)}⟩,
        move e ((inEffect O (on (st e))).holds (key e) b) b) := by simp only [sys, probing, he]
    have := ih ((sys (probing st key move loses)).read e (⟨O, on⟩, b)) (fun i => on i ∩ {a | loses e → a ∈ on (st e)})
      (fun i => on' i ∩ {a | loses e → a ∈ on (st e)}) (move e ((inEffect O (on (st e))).holds (key e) b) b)
      (fun i hi => by simp only [h1 i hi]) (fun i hi => by simp only [h2 i hi, Set.empty_inter])
      fun e' he' => h3 e' (List.mem_cons_of_mem _ he')
    simp only [Sys.log, Sys.fin, hr, ha]
    exact ⟨congrArg _ this.1, this.2⟩

theorem imposes_of_lasting : type_of% @Cascade.Organization.Occupancy.LosingLinks.imposes_of_lasting := by
  classical
  rintro I ε _ st key move loses B t j X ℓ b h ⟨⟨O, on⟩, c⟩ hx hb e he hy
  have h := (present_eq _).1 h
  by_contra hn
  push Not at hn
  simp only [asks_eq] at hn
  let on' : I → Set (Fin O.n × Fin O.n) := fun i => if i ≤ st e then ∅ else on i
  have hx' : ((⟨O, on'⟩, c) : Links I × ℕ) ∈ family I B := by
    refine ⟨hx.1, fun i i' hii => ?_, hx.2.2⟩
    by_cases k : i' ≤ st e
    · simp [on', k, hii.trans k]
    · by_cases k' : i ≤ st e
      · simp [on', k']
      · simpa [on', k, k'] using hx.2.1 hii
  obtain ⟨l, r, r', d, e1, e2, e3⟩ := mask st key move loses (st e) O (toPlan t) on on' c (fun i hi => by simp [on', hi])
    (fun i hi => by simp [on', hi]) hn
  refine h _ hx _ hx' l ⟨[e], fun k => ?_⟩
  rw [e1, e2] at k
  rw [final_eq, Sys.go_append, asks_eq, ← Sys.fin_eq_go, e1] at hy
  have k := k.mp hy
  refine hb (no_links (ℓ := ℓ) ?_)
  have : r' j ∩ {a | loses e → a ∈ r' (st e)} = ∅ := by
    rw [e3 _ le_rfl]; ext a; simp [he]
  change (inEffect O (r' j ∩ {a | loses e → a ∈ r' (st e)})).holds _ _ at k
  rwa [this] at k

theorem lose (st : ε → I) (key : ε → Key) (O : Cascade.Org) (b : ℕ) (u : List ε) : ∀ on : I → Set (Fin O.n × Fin O.n),
    ∃ r, (sys (losing st key)).go u (⟨O, on⟩, b) = (⟨O, r⟩, b) ∧
      ∀ e, (e ∈ u ∨ ∀ i, on i ⊆ on (st e)) → ∀ i, r i ⊆ r (st e) := by
  induction u with
  | nil => exact fun on => ⟨on, rfl, fun e h => h.resolve_left (by simp)⟩
  | cons e u ih =>
    intro on
    obtain ⟨r, h1, h2⟩ := ih fun i => on i ∩ {a | True → a ∈ on (st e)}
    refine ⟨r, h1, fun e' h => h2 e' ?_⟩
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr fun i a ha => ⟨ha.2 trivial, ha.2⟩
      · exact .inl h
    · exact .inr fun i a ha => ⟨h i ha.1, ha.2⟩

theorem lose_fixed (st : ε → I) (key : ε → Key) (O : Cascade.Org) (b : ℕ) {r : I → Set (Fin O.n × Fin O.n)} {e : ε}
    (h : ∀ i, r i ⊆ r (st e)) : (sys (losing st key)).act e (⟨O, r⟩, b) = (⟨O, r⟩, b) := by
  have : (fun i => r i ∩ {a | True → a ∈ r (st e)}) = r := funext fun i => Set.inter_eq_left.2 fun a ha _ => h i ha
  change ((⟨O, fun i => r i ∩ {a | True → a ∈ r (st e)}⟩, b) : Links I × ℕ) = _
  rw [this]

theorem lasting_of_all : type_of% @Cascade.Organization.Occupancy.LosingLinks.lasting_of_all := by
  intro I ε st key _ w hw X ℓ b e₀ hk
  rw [present_eq, preset_eq, Sys.settles_fixed]
  have step : ∀ x ∈ family I {b}, ∃ (O : Cascade.Org) (r : I → Set (Fin O.n × Fin O.n)),
      (sys (losing st key)).go w x = (⟨O, r⟩, b) ∧ ∀ e i, r i ⊆ r (st e) := by
    rintro ⟨⟨O, on⟩, c⟩ ⟨-, -, rfl⟩
    obtain ⟨r, h1, h2⟩ := lose st key O c w on
    exact ⟨O, r, h1, fun e => h2 e (.inl (hw e))⟩
  have stop : ∀ x ∈ family I {b}, (sys (losing st key)).go (w ++ [e₀]) x = (sys (losing st key)).go w x := by
    intro x hx
    obtain ⟨O, r, h1, h2⟩ := step x hx
    rw [Sys.go_append, h1]; exact lose_fixed st key O b (h2 e₀)
  refine Sys.ListSettles.for_good (fun x hx y hy o => ?_) fun x hx e => ?_
  · rw [stop x hx, stop y hy]
    have o := ((Sys.out_append_eq _ _ _ _ _).1 o).2
    obtain ⟨O, r, h1, h2⟩ := step x hx
    obtain ⟨O', r', h1', h2'⟩ := step y hy
    rw [h1, h1'] at o ⊢
    have o := (List.cons.inj o).1
    change (inEffect O (r (st e₀))).holds (key e₀) b = (inEffect O' (r' (st e₀))).holds (key e₀) b at o
    rw [hk] at o; exact fun d => d o
  · obtain ⟨O, r, h1, h2⟩ := step x hx
    rw [stop x hx, h1]; exact lose_fixed st key O b (h2 e)
end

end RivalCompare
