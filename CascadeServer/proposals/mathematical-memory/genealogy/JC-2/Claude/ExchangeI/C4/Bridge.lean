import Evidence
import CascadeMemory.Settling.Remedies.ChangingAccess
import CascadeMemory.Organization.Occupancy.LosingLinks
import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Inquiry.Issues.MentionSome
import Cascade.Observation
import CascadeMemory.FutureTests.Calculus.Basic

/-! # The present definitions as instances of the smallest Inquiry -/

set_option autoImplicit false
namespace Small.Bridge
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Model Pairs separates disagreements preset)
open Cascade.Inquiry.DisturbingTests

/-! ## Questions -/
theorem mentionSome_eq {X Y : Type} (R : X → Y → Prop) : Inquiry.Resolution.mentionSome R = issue R := rfl
theorem partIssue_eq {X Z : Type} (q : X → Z) : Inquiry.Resolution.partIssue q = issue fun x z => q x = z := rfl
theorem obstruction_iff {X : Type} (I : Set (Set X)) (S P : Set X) :
    P ∈ least Iᶜ S ↔ P ⊆ S ∧ Cascade.Inquiry.Issues.MentionSome.IsObstruction I P := by
  rw [Cascade.Inquiry.Issues.MentionSome.isObstruction_iff_minimal]; rfl
theorem grounds_eq {G : Type} (U : Set (Set G)) (C : Set G) : Cascade.Withdrawal.Grounds U C = least U C := by
  ext P
  simp only [Cascade.Withdrawal.Grounds, Cascade.Withdrawal.IsGround, least, Set.mem_ofPred_eq,
    Set.minimal_iff_forall_ssubset]

theorem resolves_iff {X O Z : Type} [Nonempty Z] (S : Set X) (t : X → O) (q : X → Z) :
    Cascade.Observation.Resolves S t q ↔ (Open (reading fun _ : Unit => t) () S ∧
      ∀ o, post (reading fun _ : Unit => t) () o S ∈ issue fun x z => q x = z) :=
  (Cases.exact_test (fun _ : Unit => t) () q S).symm

theorem post_eq {X O : Type} (R : O → X → X → Prop) (o : O) (S : Set X) :
    Cascade.FutureTests.Calculus.post R o S = im (R o) S := rfl

/-! ## Budget and access: `SettleableFrom`, hence `Settleable` and `SettleableD` -/
section
open Cascade.Settling Cascade.Settling.Remedies
variable {X Y ι O Q : Type}

/-- The state of access is part of the situation, and a test out of access cannot be performed. -/
def access (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) : Acts (Q × X) ι O :=
  fun i p o p' => i ∈ acc p.1 ∧ t i p.2 = o ∧ p' = (next p.1 i o, p.2)

theorem settleableFrom_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q)
    (n : ℕ) (q : Q) (Γ : Set X) :
    SettleableFrom R t acc next q n Γ ↔
      WinIn (access t acc next) (issue fun p y => R p.2 y) n ({q} ×ˢ Γ) := by
  have now {q : Q} {Γ : Set X} : ({q} ×ˢ Γ ∈ issue fun (p : Q × X) y => R p.2 y) ↔ ∃ y, ∀ x ∈ Γ, R x y :=
    ⟨fun ⟨y, h⟩ => ⟨y, fun x hx => h (q, x) ⟨rfl, hx⟩⟩, fun ⟨y, h⟩ => ⟨y, fun p hp => h _ hp.2⟩⟩
  induction n generalizing q Γ with
  | zero =>
    rw [WinIn, now]
    constructor
    · rintro ⟨_ | _, hw, hs⟩
      exacts [⟨_, hs⟩, hw.elim]
    · exact fun ⟨y, h⟩ => ⟨.done y, trivial, h⟩
  | succ n ih =>
    have hp {i : ι} (hi : i ∈ acc q) (o : O) :
        post (access t acc next) i o ({q} ×ˢ Γ) = {next q i o} ×ˢ cell t Γ i o := by
      ext ⟨q', x'⟩
      constructor
      · rintro ⟨⟨q0, x⟩, ⟨h0, hx⟩, -, ho, h⟩
        cases h0; cases h; exact ⟨rfl, hx, ho⟩
      · rintro ⟨h0, hx, ho⟩
        cases h0; exact ⟨(q, x'), ⟨rfl, hx⟩, hi, ho, rfl⟩
    rw [WinIn, now]
    constructor
    · rintro ⟨_ | ⟨i, k⟩, hw, hs⟩
      · exact .inl ⟨_, hs⟩
      · obtain ⟨hi, h⟩ := settlesFrom_ask_iff.1 ⟨k, hw, hs⟩
        refine .inr ⟨i, ?_, fun o => hp hi o ▸ (ih _ _).1 (h o)⟩
        rintro ⟨q', x⟩ ⟨h0, -⟩
        cases h0; exact ⟨_, _, hi, rfl, rfl⟩
    · rintro (⟨y, h⟩ | ⟨i, ho, h⟩)
      · exact ⟨.done y, trivial, h⟩
      · obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
        · exact ‹Nonempty Y›.elim fun y => ⟨.done y, trivial, fun _ h => h.elim⟩
        · obtain ⟨_, _, hi, -⟩ := ho (q, x) ⟨rfl, hx⟩
          obtain ⟨k, hk⟩ := settlesFrom_ask_iff.2 ⟨hi, fun o => (ih _ _).2 (hp hi o ▸ h o)⟩
          exact ⟨_, hk⟩
end

/-! ## Disturbing tests: `Model.adaptive` and `Model.fixed` -/
section
variable {X E Y Z : Type}

abbrev ofModel (M : Model X E Y) : Acts X E Y := exact M.read M.effect

/-- The pairs still to be told apart, from the state that carries the original value. -/
def pairs (U : Set (Z × X)) : Pairs X := fun x x' => ∃ z z', (z, x) ∈ U ∧ (z', x') ∈ U ∧ z ≠ z'

theorem pairs_branch (M : Model X E Y) (U : Set (Z × X)) (e : E) (y : Y) :
    M.branch (pairs U) e y = pairs (post (carry Z (ofModel M)) e y U) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨x, x', ⟨z, z', h, h', hne⟩, h1, h2, h3, h4⟩
    exact ⟨z, z', ⟨_, h, rfl, h1, h3⟩, ⟨_, h', rfl, h2, h4⟩, hne⟩
  · rintro ⟨z, z', ⟨⟨_, x⟩, h, h0, h1, h3⟩, ⟨⟨_, x'⟩, h', h0', h2, h4⟩, hne⟩
    cases h0; cases h0'
    exact ⟨x, x', ⟨z, z', h, h', hne⟩, h1, h2, h3, h4⟩

theorem told_iff [Nonempty Z] (U : Set (Z × X)) : U ∈ (told : Set (Set (Z × X))) ↔ ∀ x x', ¬ pairs U x x' := by
  constructor
  · rintro ⟨z, h⟩ x x' ⟨a, b, ha, hb, hne⟩; exact hne ((h _ ha).trans (h _ hb).symm)
  · intro h
    obtain rfl | ⟨⟨z, x⟩, hx⟩ := U.eq_empty_or_nonempty
    · exact (empty_mem_issue_iff _).2 ‹_›
    · exact ⟨z, fun ⟨z', x'⟩ hx' => by_contra fun hne => h _ _ ⟨z', z, hx', hx, hne⟩⟩

theorem adaptive_iff [Nonempty Z] (M : Model X E Y) (F : X → Prop) (q : X → Z) :
    M.adaptive (disagreements F q) ↔ Win (carry Z (ofModel M)) told (origin q {x | F x}) := by
  have hD : disagreements F q = pairs (origin q {x | F x}) := by
    funext x x'
    apply propext
    exact ⟨fun ⟨h, h', hne⟩ => ⟨_, _, ⟨h, rfl⟩, ⟨h', rfl⟩, hne⟩,
      by rintro ⟨a, b, ⟨h, ha⟩, ⟨h', hb⟩, hne⟩; exact ⟨h, h', fun e => hne (ha.trans (e.trans hb.symm))⟩⟩
  rw [hD]
  generalize origin q {x | F x} = U
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing U with
    | done _ => exact .now ((told_iff U).2 fun x x' h => ht x x' h rfl)
    | ask e k ih =>
      rw [M.ask_iff] at ht
      exact .ask e (fun p _ => ⟨_, (p.1, M.effect e p.2), rfl, rfl, rfl⟩) fun o => ih o _ (pairs_branch M U e o ▸ ht o)
  · intro w
    induction w with
    | now h => exact ⟨.done (), fun x x' hx _ => (told_iff _).1 h x x' hx⟩
    | ask e _ _ ih =>
      choose k hk using ih
      exact ⟨.ask e k, (M.ask_iff _ _ _).2 fun y => by rw [pairs_branch]; exact hk y⟩

theorem fixed_iff [Nonempty Z] [Nonempty Y] (M : Model X E Y) (F : X → Prop) (q : X → Z) :
    M.fixed (disagreements F q) ↔ ∃ w, Fixed (carry Z (ofModel M)) told w (origin q {x | F x}) := by
  have hD : disagreements F q = pairs (origin q {x | F x}) := by
    funext x x'
    apply propext
    exact ⟨fun ⟨h, h', hne⟩ => ⟨_, _, ⟨h, rfl⟩, ⟨h', rfl⟩, hne⟩,
      by rintro ⟨a, b, ⟨h, ha⟩, ⟨h', hb⟩, hne⟩; exact ⟨h, h', fun e => hne (ha.trans (e.trans hb.symm))⟩⟩
  rw [hD]
  generalize origin q {x | F x} = U
  refine exists_congr fun w => ?_
  induction w generalizing U with
  | nil => rw [Fixed, told_iff]; exact ⟨fun h x x' hx => h x x' hx rfl, fun h x x' hx _ => h x x' hx⟩
  | cons e w ih =>
    rw [preset, M.ask_iff, Fixed]
    simp only [pairs_branch, ih]
    exact ⟨fun h => ⟨fun p _ => ⟨_, (p.1, M.effect e p.2), rfl, rfl, rfl⟩, h⟩, fun h => h.2⟩

/-- `Model.no_adaptive_iff`, from the one duality `Win.not_iff`. -/
theorem no_adaptive [Nonempty Z] (M : Model X E Y) (F : X → Prop) (q : X → Z) :
    ¬ M.adaptive (disagreements F q) ↔ ∃ L : Set (Set (Z × X)), origin q {x | F x} ∈ L ∧
      ∀ U ∈ L, U ∉ told ∧ ∀ e, ∃ o, post (carry Z (ofModel M)) e o U ∈ L := by
  have op : ∀ e U, Open (carry Z (ofModel M)) e U := fun e U p _ => ⟨_, (p.1, M.effect e p.2), rfl, rfl, rfl⟩
  rw [adaptive_iff, Win.not_iff]
  simp only [op, true_implies]
end

/-! ## Withdrawal with dependents: `Revision.Inquiry` as plain reports on a larger situation -/
section
open Cascade.Inquiry.Revision
variable {M Tok : Type}

theorem withdraw_is_plain (I : Inquiry M Tok) (W : Set Tok) :
    (I.withdraw W).fam =
      Prod.fst '' ({p : M × Set Tok | p.1 ∈ (I.withdraw p.2ᶜ).fam} ∩ ⋂ g ∈ Wᶜ, {p | g ∈ p.2}) := by
  have h := dependence_is_situation (fun C => (I.withdraw Cᶜ).fam)
    (fun C D hCD m hm => ⟨hm.1, fun t ht => hm.2 t ⟨ht.1, fun s hs => ht.2 s fun hs' => hs (hCD hs')⟩⟩) Wᶜ
  simpa only [compl_compl] using h
end

/-! ## An outside client: `LosingLinks.imposes_of_original`, re-proved from `Small.Losing.run_cut` -/
section
set_option linter.unusedSectionVars false
open Cascade Cascade.FinHigraph Cascade.Reference Cascade.Organization.Occupancy.LosingLinks
variable {I ε : Type} [Preorder I] {st : ε → I} {key : ε → Key} {move : ε → Prop → ℕ → ℕ} {loses : ε → Prop} {B : Set ℕ}

abbrev S (x : Links I × ℕ) : Losing.Sys Org (fun O => Fin O.n × Fin O.n) I ℕ := ⟨x.1.org, x.1.on, x.2⟩
noncomputable abbrev look (key : ε → Key) (O : Org) (e : ε) (A : Set (Fin O.n × Fin O.n)) (b : ℕ) : Prop :=
  (inEffect O A).holds (key e) b

/-- A tree without answers, as a plan that replies its record. -/
def record : AdaptivePlans.Tree ε Prop → List Prop → Plan ε Prop (List Prop)
  | .done _, l => .stop l
  | .ask e k, l => .ask e fun o => record (k o) (l ++ [o])

theorem run_record (t : AdaptivePlans.Tree ε Prop) (l : List Prop) (x : Links I × ℕ) :
    ((record t l).run (Losing.rd st (look key)) (Losing.ef st (look key) move loses) (S x)).2.2 =
        l ++ (probing st key move loses).run t x ∧
      (((record t l).run (Losing.rd st (look key)) (Losing.ef st (look key) move loses) (S x)).1.map Prod.fst) =
        (probing st key move loses).asks t x := by
  induction t generalizing l x with
  | done => exact ⟨(List.append_nil l).symm, rfl⟩
  | ask e k ih =>
    obtain ⟨h1, h2⟩ := ih ((probing st key move loses).read e x) (l ++ [(probing st key move loses).read e x])
      ((probing st key move loses).effect e x)
    refine ⟨h1.trans (by simp [Model.run]), ?_⟩
    simp only [record, Plan.run, List.map_cons, Model.asks]
    exact congrArg (e :: ·) h2

theorem imposes_of_original' {t : AdaptivePlans.Tree ε Prop} {j : I} {X ℓ b : ℕ}
    (ht : separates (disagreements (· ∈ family I B) fun x => (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b)
      ((probing st key move loses).run t))
    {x : Links I × ℕ} (hx : x ∈ family I B) (hc : ¬ x.1.org.atoms.constituent X b)
    (hr : (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b) :
    ∃ e ∈ (probing st key move loses).asks t x, st e ≤ j := by
  by_contra hn
  push Not at hn
  have h := Losing.run_cut st (look key) move loses (m := j) (record t []) (S x) (fun a ha => hn a.1 (by
    rw [← (run_record t [] x).2]; exact List.mem_map_of_mem ha))
  have e1 := (run_record (st := st) (key := key) (move := move) (loses := loses) t []
    (Cascade.Organization.Occupancy.LosingLinks.cut j x)).1
  have e2 := (run_record (st := st) (key := key) (move := move) (loses := loses) t [] x).1
  refine ht x (Cascade.Organization.Occupancy.LosingLinks.cut j x) ⟨hx, cut_mem hx, fun he => ?_⟩
    (by simpa using e2.symm.trans (h.symm.trans e1))
  have he : (inEffect x.1.org ((Cascade.Organization.Occupancy.LosingLinks.cut j x).1.on j)).holds (.reaches X ℓ) b := (iff_of_eq he).1 hr
  rw [cut_on_of_le le_rfl] at he
  exact hc (reaches_none.1 he)
end

end Small.Bridge

#print axioms Small.Bridge.settleableFrom_iff
#print axioms Small.Bridge.adaptive_iff
#print axioms Small.Bridge.fixed_iff
#print axioms Small.Bridge.no_adaptive
#print axioms Small.Bridge.withdraw_is_plain
#print axioms Small.Bridge.imposes_of_original'
#print axioms Small.Bridge.obstruction_iff
#print axioms Small.Bridge.grounds_eq
#print axioms Small.Bridge.resolves_iff
