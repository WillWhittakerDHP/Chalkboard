import Acts

/-!
# Exact acts, and when one list does for all

A list of exact acts is an exact act, and so is a plan.  On a finite family that the acts do not leave, if each pair of
situations can be dealt with by some list, one list deals with all, and its length is bounded.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Acts

variable {X E O Y Z ι P : Type*}

/-- The situation after a list of effects. -/
def after (eff : E → X → X) (w : List E) (x : X) : X := w.foldl (fun z e => eff e z) x

def readings (read : E → X → O) (eff : E → X → X) : List E → X → List O
  | [], _ => []
  | e :: w, x => read e x :: readings read eff w (eff e x)

section
variable {read : E → X → O} {eff : E → X → X}

@[simp] theorem after_nil (x : X) : after eff [] x = x := rfl
@[simp] theorem after_cons (e : E) (w : List E) (x : X) : after eff (e :: w) x = after eff w (eff e x) := rfl
theorem after_append (v w : List E) (x : X) : after eff (v ++ w) x = after eff w (after eff v x) := by
  simp [after, List.foldl_append]

theorem readings_append (v w : List E) (x : X) :
    readings read eff (v ++ w) x = readings read eff v x ++ readings read eff w (after eff v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons e v ih => simp [readings, ih]

theorem length_readings (w : List E) (x : X) : (readings read eff w x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => simp [readings, ih]

theorem readings_append_inj {v w : List E} {x y : X}
    (h : readings read eff (v ++ w) x = readings read eff (v ++ w) y) :
    readings read eff v x = readings read eff v y ∧
      readings read eff w (after eff v x) = readings read eff w (after eff v y) := by
  rw [readings_append, readings_append] at h
  exact List.append_inj h (by rw [length_readings, length_readings])

theorem after_mem {F : Set X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (w : List E) {x : X} (hx : x ∈ F) :
    after eff w x ∈ F := by
  induction w generalizing x with
  | nil => exact hx
  | cons e w ih => exact ih (hF e x hx)

/-- A list of exact acts, as one exact act. -/
abbrev lists (read : E → X → O) (eff : E → X → X) : Act X (List E) (List O) := exact (readings read eff) (after eff)

/-- A list done without looking. -/
abbrev blindly (eff : E → X → X) : Act X (List E) Unit := exact (fun _ _ => ()) (after eff)

theorem post_blindly (w : List E) (o : Unit) (Γ : Set X) : post (blindly eff) w o Γ = after eff w '' Γ :=
  Set.ext fun _ => ⟨fun ⟨x, hx, _, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, rfl, h⟩⟩

/-- What is settled and stays so whatever act of `T` comes next. -/
def Lasting (T : Act X E O) (I : Set (Set X)) : Set (Set X) := {Γ | ∀ e o, post T e o Γ ∈ I}

/-- The same `f` now and after any further acts. -/
def Alike (eff : E → X → X) (f : X → Z) (x y : X) : Prop := ∀ u, f (after eff u x) = f (after eff u y)

theorem lasting_blindly (f : X → Z) : Lasting (blindly eff) (told f) = told fun x w => f (after eff w x) := by
  ext Γ
  simp only [Lasting, Set.mem_ofPred_eq, post_blindly, mem_answers_reply]
  constructor
  · intro h
    choose a ha using fun w => h w ()
    exact ⟨a, fun x hx => funext fun w => ha w _ ⟨x, hx, rfl⟩⟩
  · rintro ⟨a, ha⟩ w _
    exact ⟨a w, by rintro _ ⟨x, hx, rfl⟩; exact congrFun (ha x hx) w⟩

/-- The list `v` deals with `x` and `y`: its readings tell them apart, or leave them alike for good. -/
def Deals (read : E → X → O) (eff : E → X → X) (f : X → Z) (v : List E) (x y : X) : Prop :=
  readings read eff v x = readings read eff v y → Alike eff f (after eff v x) (after eff v y)

theorem Alike.after {f : X → Z} {x y : X} (h : Alike eff f x y) (w : List E) :
    Alike eff f (after eff w x) (after eff w y) := fun u => by
  rw [← after_append, ← after_append]; exact h _

theorem Deals.append {f : X → Z} {v : List E} {x y : X} (h : Deals read eff f v x y) (w : List E) :
    Deals read eff f (v ++ w) x y := fun hr => by
  rw [after_append, after_append]; exact (h (readings_append_inj hr).1).after w

/-- A shortest way to a goal repeats no position. -/
theorem exists_short {act : E → P → P} {A : Finset P} (hA : ∀ e, ∀ p ∈ A, act e p ∈ A) {p : P} (hp : p ∈ A)
    {G : Set P} (h : ∃ w, after act w p ∈ G) : ∃ w, w.length < A.card ∧ after act w p ∈ G := by
  classical
  have h' : ∃ n, ∃ w : List E, w.length = n ∧ after act w p ∈ G := h.elim fun w hw => ⟨_, w, rfl, hw⟩
  obtain ⟨w, hw, hG⟩ := Nat.find_spec h'
  refine ⟨w, ?_, hG⟩
  have inj : Set.InjOn (fun i => after act (w.take i) p) (Finset.range (w.length + 1)) := by
    have key : ∀ i j, i < j → j ≤ w.length → after act (w.take i) p ≠ after act (w.take j) p := by
      intro i j hij hj he
      refine Nat.find_min h' (m := (w.take i ++ w.drop j).length) ?_ ⟨_, rfl, ?_⟩
      · rw [← hw]; simp only [List.length_append, List.length_take, List.length_drop]; omega
      · rw [after_append, he, ← after_append, List.take_append_drop]; exact hG
    intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact (key i j h (by omega) he).elim
    · exact h
    · exact (key j i h (by omega) he.symm).elim
  have := Finset.card_le_card_of_injOn _ (fun i _ => after_mem (F := (A : Set P)) (fun e x hx => hA e x hx) _ hp) inj
  rwa [Finset.card_range] at this

theorem Deals.short {f : X → Z} {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) {x y : X} (hx : x ∈ F) (hy : y ∈ F)
    (h : ∃ v, Deals read eff f v x y) : ∃ v, v.length ≤ F.card * F.card ∧ Deals read eff f v x y := by
  classical
  let act : E → X × X → X × X := fun e p => (eff e p.1, eff e p.2)
  have ha (w : List E) (p : X × X) : after act w p = (after eff w p.1, after eff w p.2) := by
    induction w generalizing p with
    | nil => rfl
    | cons e w ih => exact ih _
  let G : Set (X × X) := {p | (∃ e, read e p.1 ≠ read e p.2) ∨ Alike eff f p.1 p.2}
  have hG : ∃ w, after act w (x, y) ∈ G := by
    obtain ⟨v, hv⟩ := h
    by_contra hn
    push Not at hn
    have same : ∀ v : List E, readings read eff v x = readings read eff v y := by
      intro v
      induction v using List.reverseRecOn with
      | nil => rfl
      | append_singleton v e ih =>
        rw [readings_append, readings_append, ih]
        have := hn v
        rw [ha] at this
        simp only [G, Set.mem_ofPred_eq, not_or, not_exists, not_not] at this
        simp [readings, this.1 e]
    exact hn v (by rw [ha]; exact .inr (hv (same v)))
  obtain ⟨w, hw, hG⟩ := exists_short (A := F ×ˢ F) (fun e p hp => by
    rw [Finset.mem_product] at hp ⊢; exact ⟨hF e _ hp.1, hF e _ hp.2⟩) (Finset.mk_mem_product hx hy) hG
  rw [Finset.card_product] at hw
  rw [ha] at hG
  rcases hG with ⟨e, he⟩ | h
  · refine ⟨w ++ [e], by simpa using hw, fun hr => ?_⟩
    have := (readings_append_inj hr).2
    simp only [readings, List.cons.injEq, and_true] at this
    exact (he this).elim
  · exact ⟨w, hw.le, fun _ => h⟩

/-- **One list for all.**  On a finite family that the acts do not leave, if every pair can be dealt with, one list of at
most `|F|⁴` acts deals with every pair. -/
theorem exists_list {f : X → Z} {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ v, Deals read eff f v x y) :
    ∃ w : List E, w.length ≤ F.card * F.card * (F.card * F.card) ∧ ∀ x ∈ F, ∀ y ∈ F, Deals read eff f w x y := by
  have key : ∀ L : List (X × X), (∀ p ∈ L, p.1 ∈ F ∧ p.2 ∈ F) → ∃ w : List E, w.length ≤ L.length * (F.card * F.card) ∧
      ∀ p ∈ L, Deals read eff f w p.1 p.2 := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], by simp, by simp⟩
    | cons p L ih =>
      intro hL
      obtain ⟨w, hw, hd⟩ := ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have hp := hL p (by simp)
      have hx := after_mem (F := (F : Set X)) (eff := eff) (fun e x hx => hF e x hx) w hp.1
      have hy := after_mem (F := (F : Set X)) (eff := eff) (fun e x hx => hF e x hx) w hp.2
      obtain ⟨v, hv, hdv⟩ := Deals.short hF hx hy (h _ hx _ hy)
      refine ⟨w ++ v, ?_, List.forall_mem_cons.2 ⟨fun hr => ?_, fun q hq => (hd q hq).append v⟩⟩
      · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
      · rw [after_append, after_append]; exact hdv (readings_append_inj hr).2
  obtain ⟨w, hw, hd⟩ := key (F ×ˢ F).toList fun p hp => Finset.mem_product.1 (Finset.mem_toList.1 hp)
  refine ⟨w, by simpa using hw, fun x hx y hy => hd (x, y) (Finset.mem_toList.2 (Finset.mk_mem_product hx hy))⟩

/-! ## A plan is an exact act -/

/-- The acts done and what they read. -/
def Plan.trace (read : E → X → O) (eff : E → X → X) : Plan E O → X → List (E × O)
  | .stop, _ => []
  | .ask e k, x => (e, read e x) :: (k (read e x)).trace read eff (eff e x)

/-- The situation a plan leaves. -/
def Plan.final (read : E → X → O) (eff : E → X → X) : Plan E O → X → X
  | .stop, x => x
  | .ask e k, x => (k (read e x)).final read eff (eff e x)

abbrev plans (read : E → X → O) (eff : E → X → X) : Act X (Plan E O) (List (E × O)) :=
  exact (Plan.trace read eff) (Plan.final read eff)

theorem Plan.leads_exact_iff {I : Set (Set X)} (hI : Down I) (h0 : ∅ ∈ I) : ∀ (p : Plan E O) (Γ : Set X),
    p.Leads (exact read eff) I Γ ↔ ∀ h, post (plans read eff) p h Γ ∈ I
  | .stop, Γ => by
    constructor
    · intro h l
      refine hI ?_ h
      rintro _ ⟨x, hx, -, rfl⟩
      exact hx
    · intro h
      refine hI ?_ (h [])
      exact fun x hx => ⟨x, hx, rfl, rfl⟩
  | .ask e k, Γ => by
    simp only [Plan.Leads, exact_open, true_and, fun o => Plan.leads_exact_iff hI h0 (k o)]
    constructor
    · rintro h (_ | ⟨⟨e', o⟩, l⟩)
      · exact hI (by rintro _ ⟨x, -, h, -⟩; cases h) h0
      · refine hI ?_ (h o l)
        rintro _ ⟨x, hx, h, rfl⟩
        obtain ⟨h1, h2⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact ⟨_, ⟨x, hx, rfl, rfl⟩, h2, rfl⟩
    · intro h o l
      refine hI ?_ (h ((e, o) :: l))
      rintro _ ⟨_, ⟨x, hx, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩

theorem Plan.final_eq (p : Plan E O) (x : X) : p.final read eff x = after eff ((p.trace read eff x).map Prod.fst) x := by
  induction p generalizing x with
  | stop => rfl
  | ask e k ih => exact ih _ _

/-- Doing blindly what a plan did on `x` shows as much of `x` as the plan did. -/
theorem Plan.trace_eq_of_readings (p : Plan E O) {x y : X}
    (h : readings read eff ((p.trace read eff x).map Prod.fst) x = readings read eff ((p.trace read eff x).map Prod.fst) y) :
    p.trace read eff y = p.trace read eff x := by
  induction p generalizing x y with
  | stop => rfl
  | ask e k ih =>
    simp only [Plan.trace, List.map_cons, readings, List.cons.injEq] at h ⊢
    rw [← h.1]
    exact ⟨rfl, ih _ h.2⟩

/-- **A change that no act done can see.**  If `c` alters neither what the acts of `A` read nor how they work, a plan
that does only acts of `A` at `x` runs at `c x` as at `x`. -/
theorem Plan.unseen {A : Set E} (c : X → X) (h : ∀ e ∈ A, ∀ x, read e (c x) = read e x ∧ eff e (c x) = c (eff e x)) :
    ∀ (p : Plan E O) (x : X), (∀ a ∈ p.trace read eff x, a.1 ∈ A) →
      p.trace read eff (c x) = p.trace read eff x ∧ p.final read eff (c x) = c (p.final read eff x)
  | .stop, x, _ => ⟨rfl, rfl⟩
  | .ask e k, x, hA => by
    simp only [Plan.trace, List.forall_mem_cons] at hA
    obtain ⟨hr, he⟩ := h e hA.1 x
    obtain ⟨h1, h2⟩ := Plan.unseen c h (k (read e x)) (eff e x) hA.2
    simp only [Plan.trace, Plan.final, hr, he, h1, h2, and_self]

end

/-! ## Losing entries of a record

A run leaves a record whose places can be lost one by one: the place `(n, true)` holds the `n`-th act, `(n, false)` its
reading.  Looking at a place is an act on runs, so the law for lost tests is the law for lost entries. -/

/-- What keeps `I` settled when the tests `L` are lost: for each situation, some smallest sufficient set avoiding `L`. -/
theorem enough_sdiff_iff {t : ι → X → O} {I : Set (Set X)} (hI : Down I) {C : Set ι} (hC : C.Finite) (L : Set ι)
    (Γ : Set X) : Enough t (C \ L) Γ I ↔
      ∀ x ∈ Γ, ∃ K ∈ least {K | {y | y ∈ Γ ∧ ∀ i ∈ K, t i y = t i x} ∈ I} C, Disjoint K L := by
  refine forall₂_congr fun x hx => ?_
  rw [post_joint]
  have hU : IsUpperSet {K : Set ι | {y | y ∈ Γ ∧ ∀ i ∈ K, t i y = t i x} ∈ I} :=
    by
    intro K K' h hK
    refine hI ?_ hK
    rintro y ⟨hy, hy'⟩
    exact ⟨hy, fun i hi => hy' i (h hi)⟩
  refine (mem_iff_least hU (hC.subset Set.sdiff_subset)).trans ⟨?_, ?_⟩
  · rintro ⟨K, hK, hm⟩
    exact ⟨K, ⟨hK.trans Set.sdiff_subset, hm⟩, Set.disjoint_left.2 fun i hi => (hK hi).2⟩
  · rintro ⟨K, ⟨hK, hm⟩, hd⟩
    exact ⟨K, fun i hi => ⟨hK hi, Set.disjoint_left.1 hd hi⟩, hm⟩

def place (a : ℕ × Bool) (h : List (E × O)) : Option (E ⊕ O) := h[a.1]?.map fun p => if a.2 then .inl p.1 else .inr p.2

/-- The record of a plan done on `Γ`, with the places `L` of the first `n` entries lost, still settles a question about
the start iff at each start some smallest sufficient set of places is untouched. -/
theorem record_survives {read : E → X → O} {eff : E → X → X} (p : Plan E O) {I : Set (Set X)} (hI : Down I) (n : ℕ)
    (L : Set (ℕ × Bool)) (Γ : Set X) :
    Enough (fun a x => place a (p.trace read eff x)) (Set.Iio n ×ˢ Set.univ \ L) Γ I ↔ ∀ x ∈ Γ,
      ∃ K ∈ least {K | {y | y ∈ Γ ∧ ∀ a ∈ K, place a (p.trace read eff y) = place a (p.trace read eff x)} ∈ I}
        (Set.Iio n ×ˢ Set.univ), Disjoint K L :=
  enough_sdiff_iff hI ((Set.finite_Iio n).prod Set.finite_univ) L Γ

end Acts
