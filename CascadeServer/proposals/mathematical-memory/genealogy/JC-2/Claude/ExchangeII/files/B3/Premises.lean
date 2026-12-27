import CascadeMemory.Withdrawal.Resolution
import CascadeMemory.Settling.Remedies.ChangingAccess
import CascadeMemory.Inquiry.DisturbingTests.PerformedTests

/-!
# Premises first

Premises admit a family of situations (`fam base prem S`); a response is warranted when it is acceptable throughout the
family.  A test is a premise that depends on the actual situation (`facts`).  No definition of the corpus is changed, and
no imported module contains a theorem of the sample.

§1 one-answer questions · §2 what blocks a resolution · §3 premises gathered one at a time · §4 tests that disturb.
-/

set_option autoImplicit false

namespace B3

open Cascade Cascade.Support Cascade.Withdrawal
open _root_.Inquiry.Resolution (Issue mentionSome partIssue)

variable {M A B P O ι : Type}

/-! ## 1. Warrant -/

/-- "The admitted family resolves the demand" is "some response is warranted". -/
theorem resolved_iff_warranted (R : M → A → Prop) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    fam base prem S ∈ mentionSome R ↔ ∃ a, Warrants R base prem a S := Iff.rfl

theorem resolved_mono {R : M → A → Prop} {S T : Set M} (h : T ⊆ S) (hS : S ∈ mentionSome R) : T ∈ mentionSome R :=
  let ⟨a, ha⟩ := hS; ⟨a, fun m hm => ha m (h hm)⟩

/-- At a member of the family, a one-answer question is resolved iff everything admitted has that member's answer. -/
theorem resolved_at {q : M → A} {S : Set M} {x : M} (hx : x ∈ S) : S ∈ partIssue q ↔ ∀ y ∈ S, q y = q x :=
  ⟨fun ⟨_, h⟩ y hy => (h y hy).trans (h x hx).symm, fun h => ⟨q x, h⟩⟩

theorem resolved_iff_alike [Nonempty A] {q : M → A} {S : Set M} :
    S ∈ partIssue q ↔ ∀ x ∈ S, ∀ y ∈ S, q x = q y := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨fun _ _ h => h.elim, fun _ => ⟨Classical.arbitrary A, fun _ h => h.elim⟩⟩
  · exact (resolved_at hx).trans ⟨fun h y hy z hz => (h y hy).trans (h z hz).symm, fun h y hy => h y hy x hx⟩

/-- The premises that tests supply at the situation `x`. -/
abbrev facts (t : ι → M → O) (x : M) : ι → M → Prop := fun i y => t i y = t i x

/-- **Actual premises.**  Premises that may depend on the situation, and are true of it, warrant the answer everywhere
iff no situation admits, by its own premises, one with another answer.  No answer need exist. -/
theorem everywhere_iff (q : M → A) (Γ : Set M) (prem : M → P → M → Prop) (S : Set P)
    (h : ∀ x ∈ Γ, ∀ p ∈ S, prem x p x) :
    (∀ x ∈ Γ, fam Γ (prem x) S ∈ partIssue q) ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, (∀ p ∈ S, prem x p y) → q y = q x :=
  forall₂_congr fun x hx => (resolved_at (S := fam Γ (prem x) S) (x := x) ⟨hx, h x hx⟩).trans
    ⟨fun h y hy hp => h y ⟨hy, hp⟩, fun h y hy => h y hy.1 hy.2⟩

theorem battery_iff (q : M → A) (t : ι → M → O) (J : Set ι) (Γ : Set M) :
    (∀ x ∈ Γ, fam Γ (facts t x) J ∈ partIssue q) ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := by
  rw [everywhere_iff q Γ (facts t) J fun _ _ _ _ => rfl]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  constructor
  · intro h hq; by_contra hc; push Not at hc; exact hq (h fun i hi => (hc i hi).symm).symm
  · intro h he; by_contra hq; obtain ⟨i, hi, hn⟩ := h (Ne.symm hq); exact hn (he i hi).symm

/-- **Possible reports.**  The report `o` is the premise "the situation can give `o`"; a situation may give several, or
none.  Every report warrants an answer iff two situations that can give one report agree. -/
theorem report_iff [Nonempty A] (q : M → A) (Γ : Set M) (can : M → O → Prop) :
    (∀ o, fam Γ (fun o m => can m o) {o} ∈ partIssue q) ↔
      ∀ o, ∀ x ∈ Γ, ∀ y ∈ Γ, can x o → can y o → q x = q y := by
  simp only [resolved_iff_alike, fam, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  exact forall_congr' fun o => ⟨fun h x hx y hy h1 h2 => h x ⟨hx, h1⟩ y ⟨hy, h2⟩,
    fun h x hx y hy => h x hx.1 y hy.1 hx.2 hy.2⟩

/-! ## 2. What blocks a resolution -/

/-- An unresolved family all of whose proper parts are resolved. -/
abbrev Blocks (I : Issue M) (S : Set M) : Prop := S ∉ I ∧ ∀ T, T ⊂ S → T ∈ I

/-- **Premises resolve iff they exclude part of every block**, when every unresolved part of the base has one. -/
theorem resolved_iff_excludes {I : Issue M} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) {base : Set M}
    (hc : ∀ T ⊆ base, T ∉ I → ∃ S ⊆ T, Blocks I S) (prem : P → M → Prop) (S : Set P) :
    fam base prem S ∈ I ↔ ∀ K ⊆ base, Blocks I K → ∃ m ∈ K, ∃ p ∈ S, ¬ prem p m := by
  constructor
  · intro h K hK hb
    by_contra hn
    push Not at hn
    exact hb.1 (hI (fam base prem S) K (fun m hm => ⟨hK hm, fun p hp => hn m hm p hp⟩) h)
  · intro h
    by_contra hn
    obtain ⟨K, hK, hb⟩ := hc (fam base prem S) (fun _ hm => hm.1) hn
    obtain ⟨m, hm, p, hp, hx⟩ := h K (fun _ hm => (hK hm).1) hb
    exact hx ((hK hm).2 p hp)

theorem exists_block {I : Issue M} {T : Set M} (hT : T.Finite) (hn : T ∉ I) : ∃ S ⊆ T, Blocks I S := by
  obtain ⟨S, hS, hm⟩ := (hT.finite_subsets.subset (t := {S | S ⊆ T ∧ S ∉ I}) (by exact fun _ h => h.1)).exists_le_minimal
    (a := T) ⟨subset_rfl, hn⟩
  exact ⟨S, hS, hm.prop.2, fun U hU => by_contra fun h => hU.2 (hm.le_of_le (y := U) ⟨hU.1.trans hS, h⟩ hU.1)⟩

theorem blocks_iff_pair [Nonempty A] (q : M → A) (S : Set M) :
    Blocks (partIssue q) S ↔ ∃ x y, q x ≠ q y ∧ S = {x, y} := by
  constructor
  · rintro ⟨hS, hs⟩
    rw [resolved_iff_alike] at hS
    push Not at hS
    obtain ⟨x, hx, y, hy, hxy⟩ := hS
    refine ⟨x, y, hxy, by_contra fun hne => hxy ?_⟩
    have hp : ({x, y} : Set M) ⊆ S := Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
    exact resolved_iff_alike.1 (hs _ (hp.ssubset_of_ne (Ne.symm hne))) x (.inl rfl) y (.inr rfl)
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨fun h => hxy (resolved_iff_alike.1 h x (.inl rfl) y (.inr rfl)), fun T hT => resolved_iff_alike.2 ?_⟩
    intro a ha b hb
    by_contra hab
    refine hT.2 ?_
    rcases hT.1 ha with rfl | rfl <;> rcases hT.1 hb with rfl | rfl
    exacts [(hab rfl).elim, Set.insert_subset ha (Set.singleton_subset_iff.2 hb),
      Set.insert_subset hb (Set.singleton_subset_iff.2 ha), (hab rfl).elim]

/-- With one answer per situation every unresolved family contains a block, finite or not. -/
theorem pair_complete [Nonempty A] (q : M → A) (T : Set M) (h : T ∉ partIssue q) :
    ∃ S ⊆ T, Blocks (partIssue q) S := by
  rw [resolved_iff_alike] at h
  push Not at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.2 hy), (blocks_iff_pair q _).2 ⟨x, y, hxy, rfl⟩⟩

/-- Tests resolve everywhere iff some test tells apart two members of every unresolved group. -/
theorem battery_iff_breaks {I : Issue M} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) (t : ι → M → O) (J : Set ι)
    (Γ : Set M) : (∀ x ∈ Γ, fam Γ (facts t x) J ∈ I) ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ I → ∃ i ∈ J, ∃ x ∈ S, ∃ y ∈ S, t i x ≠ t i y := by
  constructor
  · rintro h S hS ⟨x, hx⟩ hn
    by_contra hc
    push Not at hc
    exact hn (hI (fam Γ (facts t x) J) S (fun y hy => ⟨hS hy, fun i hi => hc i hi y hy x hx⟩) (h x (hS hx)))
  · intro h x hx
    by_contra hn
    obtain ⟨i, hi, a, ha, b, hb, hab⟩ := h (fam Γ (facts t x) J) (fun _ h => h.1) ⟨x, hx, fun _ _ => rfl⟩ hn
    exact hab ((ha.2 i hi).trans (hb.2 i hi).symm)

/-! ## 3. Premises gathered one at a time

A position records what is known and what may be asked.  `Can n s`: within `n` further premises a resolved position is
reached whatever they turn out to say. -/

section gathering
variable {S : Type}

def Can (done : S → Prop) (ok : S → Set ι) (next : S → ι → O → S) : ℕ → S → Prop
  | 0, s => done s
  | n + 1, s => done s ∨ ∃ i ∈ ok s, ∀ o, Can done ok next n (next s i o)

variable {done : S → Prop} {ok : S → Set ι} {next : S → ι → O → S}

theorem can_of_done {s : S} (h : done s) : ∀ n, Can done ok next n s
  | 0 => h
  | _ + 1 => .inl h

theorem Can.mono {n m : ℕ} (h : n ≤ m) {s : S} (hs : Can done ok next n s) : Can done ok next m s := by
  induction n generalizing m s with
  | zero => exact can_of_done hs m
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    exact hs.imp_right fun ⟨i, hi, h'⟩ => ⟨i, hi, fun o => ih (by omega) (h' o)⟩

/-- Positions from which every permitted premise can turn out so as to stay among them are never resolved. -/
theorem not_can_of_trap {C : Set S} (hC : ∀ s ∈ C, ¬ done s ∧ ∀ i ∈ ok s, ∃ o, next s i o ∈ C) (n : ℕ) :
    ∀ s ∈ C, ¬ Can done ok next n s := by
  induction n with
  | zero => exact fun s hs => (hC s hs).1
  | succ n ih =>
    rintro s hs (h | ⟨i, hi, h⟩)
    · exact (hC s hs).1 h
    · obtain ⟨o, ho⟩ := (hC s hs).2 i hi
      exact ih _ ho (h o)

/-- **One trap for all allowances**, when allowances for the outcomes of one premise have a common bound. -/
theorem forall_not_can_iff (hb : ∀ s, ∀ i ∈ ok s, (∀ o, ∃ n, Can done ok next n (next s i o)) →
    ∃ m, ∀ o, Can done ok next m (next s i o)) (s : S) :
    (∀ n, ¬ Can done ok next n s) ↔ ∃ C : Set S, s ∈ C ∧ ∀ s ∈ C, ¬ done s ∧ ∀ i ∈ ok s, ∃ o, next s i o ∈ C := by
  refine ⟨fun h => ⟨{s | ∀ n, ¬ Can done ok next n s}, h, fun s hs => ⟨hs 0, fun i hi => ?_⟩⟩,
    fun ⟨C, hs, hC⟩ n => not_can_of_trap hC n s hs⟩
  by_contra hn
  simp only [Set.mem_ofPred_eq] at hn
  push Not at hn
  obtain ⟨m, hm⟩ := hb s i hi hn
  exact hs (m + 1) (.inr ⟨i, hi, hm⟩)

theorem Can.exists_done [Nonempty O] {n : ℕ} {s : S} (h : Can done ok next n s) : ∃ s, done s := by
  induction n generalizing s with
  | zero => exact ⟨s, h⟩
  | succ n ih => exact h.elim (fun h => ⟨s, h⟩) fun ⟨_, _, h⟩ => ih (h (Classical.arbitrary O))

end gathering

section trees
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Settling Cascade.Settling.Remedies
variable {X Y Q : Type}

/-- The position: a state of access and the family still admitted. -/
abbrev Go (done : Set X → Prop) (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) : ℕ → Q × Set X → Prop :=
  Can (fun s => done s.2) (fun s => acc s.1) fun s i o => (next s.1 i o, cell t s.2 i o)

/-- What holds of the family at every leaf of a tree. -/
def Leaves (L : Y → Set X → Prop) (t : ι → X → O) : Tree ι O Y → Set X → Prop
  | .done y, Γ => L y Γ
  | .ask i k, Γ => ∀ o, Leaves L t (k o) (cell t Γ i o)

/-- **Procedures are positions reached**: a tree within an allowance exists iff its leaves can be reached. -/
theorem exists_tree_iff (L : Y → Set X → Prop) (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) (n : ℕ)
    (q : Q) (Γ : Set X) : (∃ σ : Tree ι O Y, σ.WithinFrom acc next q n ∧ Leaves L t σ Γ) ↔
      Go (fun Γ => ∃ y, L y Γ) t acc next n (q, Γ) := by
  induction n generalizing q Γ with
  | zero =>
    constructor
    · rintro ⟨_ | _, hw, h⟩
      exacts [⟨_, h⟩, hw.elim]
    · exact fun ⟨y, h⟩ => ⟨.done y, trivial, h⟩
  | succ n ih =>
    constructor
    · rintro ⟨_ | ⟨i, k⟩, hw, h⟩
      exacts [.inl ⟨_, h⟩, .inr ⟨i, hw.1, fun o => (ih _ _).1 ⟨k o, hw.2 o, h o⟩⟩]
    · rintro (⟨y, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨.done y, trivial, h⟩
      · choose k hk using fun o => (ih _ _).2 (h o)
        exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem leaves_eq_settles (R : X → Y → Prop) (t : ι → X → O) (σ : Tree ι O Y) (Γ : Set X) :
    Leaves (fun y Γ => ∀ x ∈ Γ, R x y) t σ Γ ↔ settles R t σ Γ := by
  induction σ generalizing Γ with
  | done => rfl
  | ask i k ih => exact forall_congr' fun o => ih o _

theorem withinFrom_unit (A : Set ι) (σ : Tree ι O Y) (n : ℕ) :
    σ.WithinFrom (fun _ : Unit => A) (fun _ _ _ => ()) () n ↔ σ.Within A n := by
  induction σ generalizing n with
  | done => cases n <;> exact Iff.rfl
  | ask i k ih => cases n with
    | zero => exact Iff.rfl
    | succ n => exact and_congr_right fun _ => forall_congr' fun o => ih o n

theorem settleableFrom_iff_go (R : X → Y → Prop) (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) (n : ℕ)
    (q : Q) (Γ : Set X) : SettleableFrom R t acc next q n Γ ↔ Go (· ∈ mentionSome R) t acc next n (q, Γ) := by
  refine Iff.trans ?_ (exists_tree_iff (fun y Γ => ∀ x ∈ Γ, R x y) t acc next n q Γ)
  simp only [SettleableFrom, leaves_eq_settles]

/-- Fixed access. -/
abbrev Get (done : Set X → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  Go done t (fun _ : Unit => A) (fun _ _ _ => ()) n ((), Γ)

theorem settleable_iff_get (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) :
    Settleable R t A n Γ ↔ Get (· ∈ mentionSome R) t A n Γ := by
  rw [Get, ← settleableFrom_iff_go]
  simp only [Settleable, SettleableFrom, withinFrom_unit]

/-- More premises already in hand, or an easier goal, never hurt. -/
theorem Go.anti {done done' : Set X → Prop} (hd : ∀ Γ Γ', Γ' ⊆ Γ → done Γ → done' Γ') {t : ι → X → O}
    {acc : Q → Set ι} {next : Q → ι → O → Q} {n : ℕ} {q : Q} {Γ Γ' : Set X} (h : Γ' ⊆ Γ)
    (hs : Go done t acc next n (q, Γ)) : Go done' t acc next n (q, Γ') := by
  induction n generalizing q Γ Γ' with
  | zero => exact hd _ _ h hs
  | succ n ih => exact hs.imp (hd _ _ h) fun ⟨i, hi, hs⟩ => ⟨i, hi, fun o => ih (by exact fun x hx => ⟨h hx.1, hx.2⟩) (hs o)⟩

/-- Tests that cannot tell a group apart supply only premises that exclude nothing in it. -/
theorem not_get_of_inseparable {done : Set X → Prop} {t : ι → X → O} {A : Set ι} {Δ : Set X} (hne : Δ.Nonempty)
    (hs : ∀ i ∈ A, ∀ x ∈ Δ, ∀ y ∈ Δ, t i x = t i y) (hd : ¬ done Δ) (n : ℕ) : ¬ Get done t A n Δ := by
  obtain ⟨x, hx⟩ := hne
  refine not_can_of_trap (C := {((), Δ)}) ?_ n _ rfl
  rintro _ rfl
  exact ⟨hd, fun i hi => ⟨t i x, congrArg (Prod.mk ()) (Set.ext fun y => and_iff_left_of_imp fun hy => hs i hi y hy x hx)⟩⟩

/-- Asking every one of finitely many tests gets as far as asking can. -/
theorem get_of_finite {done : Set X → Prop} {t : ι → X → O} {B : Set ι} (h0 : done ∅) (A : Finset ι) (hA : ↑A ⊆ B)
    (Γ : Set X) (h : ∀ Δ ⊆ Γ, Δ.Nonempty → (∀ i ∈ A, ∀ x ∈ Δ, ∀ y ∈ Δ, t i x = t i y) → done Δ) :
    Get done t B A.card Γ := by
  classical
  induction A using Finset.induction_on generalizing Γ with
  | empty =>
    rcases Γ.eq_empty_or_nonempty with rfl | hne
    exacts [h0, h Γ subset_rfl hne (by simp)]
  | insert a A ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    refine .inr ⟨a, hA (by simp), fun o => ih (fun i hi => hA (by simp [Finset.mem_coe.1 hi])) _ fun Δ hΔ hne hs => ?_⟩
    refine h Δ (fun x hx => (hΔ hx).1) hne fun i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [fun x hx y hy => (hΔ hx).2.trans (hΔ hy).2.symm, hs i hi]

end trees

/-! ## 4. Tests that disturb

The record of a list is one premise about the original situation: "the list would read what it reads here". -/

section disturbing
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
variable {X E Y : Type} (D : Model X E Y)

/-- What the list reads at the original situation. -/
abbrev said (w : List E) (x : X) : List Y := D.run (preset w) x

theorem final_app (w v : List E) (x : X) : D.final (w ++ v) x = D.final v (D.final w x) := List.foldl_append

theorem said_app (w v : List E) (x : X) : said D (w ++ v) x = said D w x ++ said D v (D.final w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg (_ :: ·) (ih _)

theorem said_length (w : List E) (x : X) : (said D w x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg (· + 1) (ih _)

theorem said_app_iff {w v : List E} {x y : X} : said D (w ++ v) x = said D (w ++ v) y ↔
    said D w x = said D w y ∧ said D v (D.final w x) = said D v (D.final w y) := by
  rw [said_app, said_app]
  exact ⟨fun h => List.append_inj h (by rw [said_length, said_length]), fun h => by rw [h.1, h.2]⟩

theorem asks_list (w : List E) (x : X) : D.asks (preset w) x = w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg (e :: ·) (ih _)

/-- Along the course that `t` takes at `x`, the record of a fixed list tells whether `t` would have taken it. -/
theorem same_course {t : Tree E Y} {x y : X} (h : said D (D.asks t x) x = said D (D.asks t x) y) :
    D.run t x = D.run t y ∧ D.asks t x = D.asks t y := by
  induction t generalizing x y with
  | done => exact ⟨rfl, rfl⟩
  | ask e k ih =>
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [h1] at h2
    have := ih (D.read e y) (x := D.effect e x) (y := D.effect e y) (by simpa only [h1] using h2)
    simp only [Model.run, Model.asks, h1, this, and_self]

variable (f : X → A)

/-- All that will ever be read, and all later values of `f`. -/
def whole (x : X) (u : List E) : List Y × A := (said D u x, f (D.final u x))

/-- The list tells the two apart, or leaves nothing that ever will and no later difference in `f`. -/
def Parted (v : List E) (x y : X) : Prop := said D v x = said D v y → whole D f (D.final v x) = whole D f (D.final v y)

variable {D f}

theorem parted_app {w v : List E} {x y : X} :
    Parted D f (w ++ v) x y ↔ (said D w x = said D w y → Parted D f v (D.final w x) (D.final w y)) := by
  simp only [Parted, said_app_iff, final_app, and_imp]

theorem Parted.symm {v : List E} {x y : X} (h : Parted D f v x y) : Parted D f v y x := fun e => (h e.symm).symm

/-- If the values of `f` can be made to agree for ever, or be told apart, so can everything. -/
theorem exists_parted {x y : X}
    (h : ∃ v, said D v x = said D v y → ∀ u, f (D.final u (D.final v x)) = f (D.final u (D.final v y))) :
    ∃ v, Parted D f v x y := by
  obtain ⟨v, hv⟩ := h
  by_cases hp : Parted D f v x y
  · exact ⟨v, hp⟩
  · simp only [Parted, Classical.not_imp] at hp
    obtain ⟨hs, hn⟩ := hp
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hn
    refine ⟨v ++ u, fun he => (hu ?_).elim⟩
    exact Prod.ext (said_app_iff D |>.1 he).2 (hv hs u)

theorem final_mem {F : Finset X} (hcl : ∀ e, ∀ x ∈ F, D.effect e x ∈ F) (w : List E) : ∀ x ∈ F, D.final w x ∈ F := by
  induction w with
  | nil => exact fun _ h => h
  | cons e w ih => exact fun x hx => ih _ (hcl e x hx)

/-- A shortest list that parts two situations meets no unordered pair twice. -/
theorem exists_short_parted {F : Finset X} (hcl : ∀ e, ∀ x ∈ F, D.effect e x ∈ F) {x y : X} (hx : x ∈ F) (hy : y ∈ F)
    (h : ∃ v, Parted D f v x y) : ∃ v : List E, v.length ≤ F.card.choose 2 ∧ Parted D f v x y := by
  classical
  have h' : ∃ n, ∃ v : List E, v.length = n ∧ Parted D f v x y := h.elim fun v hv => ⟨_, v, rfl, hv⟩
  obtain ⟨v, hv, hd⟩ := Nat.find_spec h'
  have hmin (u : List E) (hu : Parted D f u x y) : v.length ≤ u.length := hv ▸ Nat.find_min' h' ⟨u, rfl, hu⟩
  refine ⟨v, ?_, hd⟩
  have early (i : Fin v.length) : ¬ Parted D f (v.take i) x y := fun hp => by
    have := hmin _ hp
    rw [List.length_take] at this
    omega
  have same (i : Fin v.length) : said D (v.take i) x = said D (v.take i) y := by_contra fun hn => early i fun e => (hn e).elim
  let g (i : Fin v.length) : Sym2 X := s(D.final (v.take i) x, D.final (v.take i) y)
  have key (i j : Fin v.length) (hij : i < j) : g i ≠ g j := by
    intro hg
    have hj : Parted D f (v.drop j) (D.final (v.take j) x) (D.final (v.take j) y) :=
      parted_app.1 (by rwa [List.take_append_drop]) (same j)
    have hi : Parted D f (v.drop j) (D.final (v.take i) x) (D.final (v.take i) y) := by
      rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exacts [hj, hj.symm]
    have := hmin (v.take i ++ v.drop j) (parted_app.2 fun _ => hi)
    simp only [List.length_append, List.length_take, List.length_drop] at this
    have : (i : ℕ) < j := hij
    omega
  have inj : Function.Injective g := fun i j hg => by
    rcases lt_trichotomy i j with h | h | h
    exacts [(key i j h hg).elim, h, (key j i h hg.symm).elim]
  have hsub : Finset.univ.image g ⊆ F.offDiag.image (Function.uncurry Sym2.mk) := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_image.2 ⟨(D.final (v.take i) x, D.final (v.take i) y), Finset.mem_offDiag.2
      ⟨final_mem hcl _ x hx, final_mem hcl _ y hy, fun e => early i fun _ => congrArg _ e⟩, rfl⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ inj, Sym2.card_image_offDiag, Finset.card_univ, Fintype.card_fin] at this

theorem ncard_image_lt {S T : Type} {s : Set S} (hs : s.Finite) {g : S → T} {a b : S} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hg : g a = g b) : (g '' s).ncard < s.ncard :=
  (Set.ncard_image_le hs).lt_of_ne fun h => hab (Set.injOn_of_ncard_image_eq h hs ha hb hg)

/-- **Few tests settle what lasts.**  On `n` situations that the tests do not leave, if every two can be parted then one
list of at most `(n - 1) * (n choose 2)` tests parts all.  Each round either adds a record or loses a future. -/
theorem exists_list_parted {F : Finset X} (hcl : ∀ e, ∀ x ∈ F, D.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ v, Parted D f v x y) :
    ∃ w : List E, w.length ≤ (F.card - 1) * F.card.choose 2 ∧ ∀ x ∈ F, ∀ y ∈ F, Parted D f w x y := by
  let r (w : List E) : ℕ := (said D w '' F).ncard
  let b (w : List E) (x : X) : List Y × (List E → List Y × A) := (said D w x, whole D f (D.final w x))
  let m (w : List E) : ℕ := (b w '' F).ncard
  have fin {T : Type} (g : X → T) : (g '' (F : Set X)).Finite := F.finite_toSet.image g
  have rm (w) : r w ≤ m w := by
    have : said D w '' F = Prod.fst '' (b w '' F) := by rw [Set.image_image]
    simp only [r, m, this]; exact Set.ncard_image_le (fin _)
  have hr (w v) : said D w '' F = List.take w.length '' (said D (w ++ v) '' F) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    rw [said_app, List.take_left' (said_length D w x)]
  let G (v : List E) (p : List Y × (List E → List Y × A)) : List Y × (List E → List Y × A) :=
    (p.1 ++ (p.2 v).1, fun u => ((p.2 (v ++ u)).1.drop v.length, (p.2 (v ++ u)).2))
  have hG (w v x) : b (w ++ v) x = G v (b w x) := by
    simp only [b, G, whole, said_app, final_app, List.drop_left' (said_length D v _)]
    rfl
  have hm (w v) : b (w ++ v) '' F = G v '' (b w '' F) := by
    rw [Set.image_image]; exact Set.image_congr fun x _ => hG w v x
  have step (w v x y) (hx : x ∈ F) (hy : y ∈ F) (hp : ¬ Parted D f w x y) (hv : Parted D f (w ++ v) x y) :
      m (w ++ v) + r w < m w + r (w ++ v) := by
    simp only [Parted, Classical.not_imp] at hp
    by_cases he : said D (w ++ v) x = said D (w ++ v) y
    · have h1 : r w ≤ r (w ++ v) := by simp only [r]; rw [hr w v]; exact Set.ncard_image_le (fin _)
      have h2 : m (w ++ v) < m w := by
        simp only [m]; rw [hm]
        refine ncard_image_lt (fin _) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (fun e => hp.2 (congrArg Prod.snd e)) ?_
        rw [← hG, ← hG]; exact Prod.ext he (hv he)
      omega
    · have h1 : m (w ++ v) ≤ m w := by simp only [m]; rw [hm]; exact Set.ncard_image_le (fin _)
      have h2 : r w < r (w ++ v) := by
        simp only [r]; rw [hr w v]
        refine ncard_image_lt (fin _) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ he ?_
        rw [said_app, said_app, List.take_left' (said_length D w x), List.take_left' (said_length D w y), hp.1]
      omega
  have loop (k : ℕ) : ∀ w, m w ≤ r w + k →
      ∃ v : List E, v.length ≤ k * F.card.choose 2 ∧ ∀ x ∈ F, ∀ y ∈ F, Parted D f (w ++ v) x y := by
    induction k with
    | zero =>
      intro w hk
      refine ⟨[], by simp, fun x hx y hy => ?_⟩
      rw [List.append_nil]
      by_contra hp
      obtain ⟨v, hv⟩ := h _ (final_mem hcl w x hx) _ (final_mem hcl w y hy)
      have := step w v x y hx hy hp (parted_app.2 fun _ => hv)
      have := rm (w ++ v)
      omega
    | succ k ih =>
      intro w hk
      by_cases hall : ∀ x ∈ F, ∀ y ∈ F, Parted D f w x y
      · exact ⟨[], by simp, by simpa using hall⟩
      push Not at hall
      obtain ⟨x, hx, y, hy, hp⟩ := hall
      have hx' := final_mem hcl w x hx
      have hy' := final_mem hcl w y hy
      obtain ⟨v, hl, hv⟩ := exists_short_parted hcl hx' hy' (h _ hx' _ hy')
      have := step w v x y hx hy hp (parted_app.2 fun _ => hv)
      obtain ⟨u, hu, hall⟩ := ih (w ++ v) (by omega)
      refine ⟨v ++ u, ?_, by simpa only [List.append_assoc] using hall⟩
      rw [List.length_append, Nat.succ_mul]; omega
  rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨[], by simp, by simp⟩
  · obtain ⟨v, hl, hv⟩ := loop (F.card - 1) [] (by
      have h1 : m [] ≤ F.card := by
        have := Set.ncard_image_le (f := b []) F.finite_toSet
        rwa [Set.ncard_coe_finset] at this
      have h2 : 0 < r [] := (Set.ncard_pos (fin _)).2 ⟨_, x, hx, rfl⟩
      omega)
    exact ⟨v, hl, hv⟩

/-- **Joint demand.**  Resolved now and after every later course is one demand on the present situation: a response for
each course.  Answers may overlap. -/
theorem lasting_iff_joint {R : X → A → Prop} (eff : E → X → X) (S : Set X) :
    (∀ w, after eff w '' S ∈ mentionSome R) ↔ S ∈ mentionSome fun x (g : List E → A) => ∀ w, R (after eff w x) (g w) := by
  simp only [mentionSome, Set.mem_ofPred_eq, Set.forall_mem_image]
  exact ⟨fun h => ⟨fun w => (h w).choose, fun x hx w => (h w).choose_spec hx⟩, fun ⟨g, h⟩ w => ⟨g w, fun x hx => h x hx w⟩⟩

/-! ### Records with losses

A strategy's record, with the readings of the tests in `L` lost, is again one premise about the original situation: "the
record would look as it looks here".  It keeps which tests were chosen. -/

variable (D)

open Classical in
/-- The tests performed, in order, each with its reading unless that is lost. -/
noncomputable def seen (L : Set E) (t : Tree E Y) (x : X) : List (E × Option Y) :=
  List.zipWith (fun e r => (e, if e ∈ L then none else some r)) (D.asks t x) (D.run t x)

theorem run_length (t : Tree E Y) (x : X) : (D.run t x).length = (D.asks t x).length := by
  induction t generalizing x with
  | done => rfl
  | ask e k ih => exact congrArg (· + 1) (ih _ _)

/-- **What a record with losses says**: which tests were performed, and the readings that are not lost. -/
theorem seen_iff {L : Set E} {t t' : Tree E Y} {x y : X} : seen D L t x = seen D L t' y ↔
    D.asks t x = D.asks t' y ∧
      ∀ (n : ℕ) (e : E), (D.asks t x)[n]? = some e → e ∉ L → (D.run t x)[n]? = (D.run t' y)[n]? := by
  have hx := run_length D t x
  have hy := run_length D t' y
  simp only [seen]
  generalize D.asks t x = a at *
  generalize D.asks t' y = b at *
  generalize D.run t x = r at *
  generalize D.run t' y = s at *
  induction a generalizing b r s with
  | nil => cases b <;> cases s <;> simp_all
  | cons e a ih =>
    obtain _ | ⟨u, r⟩ := r
    · simp at hx
    cases b with
    | nil => simp
    | cons e' b =>
      obtain _ | ⟨v, s⟩ := s
      · simp at hy
      have key := ih b r (by simpa using hx) s (by simpa using hy)
      simp only [List.zipWith_cons_cons, List.cons.injEq]
      refine (and_congr_right fun _ => key).trans ?_
      constructor
      · rintro ⟨h1, rfl, h2⟩
        obtain ⟨rfl, h1⟩ := Prod.mk.inj h1
        refine ⟨⟨rfl, rfl⟩, fun n e' hn hL => ?_⟩
        cases n with
        | zero =>
          obtain rfl : e = e' := by simpa using hn
          simpa [hL] using h1
        | succ n => simpa using h2 n e' (by simpa using hn) hL
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        refine ⟨Prod.ext rfl ?_, rfl, fun n e' hn hL => by simpa using h (n + 1) e' (by simpa using hn) hL⟩
        by_cases hL : e ∈ L
        · simp [hL]
        · simpa [hL] using h 0 e (by simp) hL

/-- With nothing lost it is the record. -/
theorem seen_empty_iff {t : Tree E Y} {x y : X} : seen D ∅ t x = seen D ∅ t y ↔ D.run t x = D.run t y := by
  rw [seen_iff]
  constructor
  · rintro ⟨h, hr⟩
    refine List.ext_getElem? fun n => ?_
    rcases hn : (D.asks t x)[n]? with _ | e
    · have h1 := List.getElem?_eq_none_iff.1 hn
      have h2 := h1; rw [h] at h2
      rw [List.getElem?_eq_none (by rwa [run_length]), List.getElem?_eq_none (by rwa [run_length])]
    · exact hr n e hn (Set.notMem_empty e)
  · intro h
    have hc : ∀ (t : Tree E Y) (x y : X), D.run t x = D.run t y → D.asks t x = D.asks t y := by
      intro t
      induction t with
      | done => exact fun _ _ _ => rfl
      | ask e k ih =>
        intro x y h
        obtain ⟨h1, h2⟩ := List.cons.inj h
        simp only [Model.asks, h1] at h2 ⊢
        exact congrArg _ (ih _ _ _ h2)
    exact ⟨hc t x y h, fun n _ _ _ => by rw [h]⟩

/-- **Losses.**  What is left of a strategy's record warrants an answer everywhere iff any two situations with different
answers led to different tests, or to different readings of a test that is not lost. -/
theorem record_iff (q : X → A) (L : Set E) (t : Tree E Y) (F : Set X) :
    (∀ x ∈ F, fam F (facts (fun _ : Unit => seen D L t) x) Set.univ ∈ partIssue q) ↔ ∀ x ∈ F, ∀ y ∈ F, q x ≠ q y →
      D.asks t x ≠ D.asks t y ∨ ∃ (n : ℕ) (e : E), (D.asks t x)[n]? = some e ∧ e ∉ L ∧ (D.run t x)[n]? ≠ (D.run t y)[n]? := by
  rw [battery_iff]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => imp_congr_right fun _ => ?_
  simp only [Set.mem_univ, true_and, exists_const, ne_eq, seen_iff, not_and_or]
  push Not
  rfl

end disturbing

end B3
