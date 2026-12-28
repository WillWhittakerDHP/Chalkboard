import Mathlib
set_option autoImplicit false
namespace F4
open Set
variable {ε O : Type*}

abbrev Edit (ε : Type*) := Set ε × Set ε
def ap (e : Edit ε) (E : Set ε) : Set ε := (E \ e.1) ∪ e.2
def run (l : List (Edit ε)) (E : Set ε) : Set ε := l.foldl (fun E e => ap e E) E
def Alike (A : Set ε → O) (E E' : Set ε) : Prop := ∀ l : List (Edit ε), A (run l E) = A (run l E')
/-- putting in or taking out `x` never changes the outcome -/
def Idle (A : Set ε → O) (x : ε) : Prop := ∀ F, A (insert x F) = A (F \ {x})
/-- nor does taking out all of `Z` -/
def IdleSet (A : Set ε → O) (Z : Set ε) : Prop := ∀ F, A F = A (F \ Z)

/-! ### Edits -/
/-- Two edits in a row are one edit. -/
theorem ap_ap (e f : Edit ε) (E : Set ε) : ap f (ap e E) = ap (e.1 ∪ f.1, (e.2 \ f.1) ∪ f.2) E := by
  ext x; simp only [ap, mem_union, mem_diff]; tauto
theorem run_one (l : List (Edit ε)) : ∃ e : Edit ε, ∀ E, run l E = ap e E := by
  induction l with
  | nil => exact ⟨(∅, ∅), fun E => by simp [run, ap]⟩
  | cons a l ih =>
    obtain ⟨e, h⟩ := ih
    exact ⟨_, fun E => (h (ap a E)).trans (ap_ap a e E)⟩
/-- Two edits do the same iff they put in the same entries and take out the same others. -/
theorem ap_eq_iff (e f : Edit ε) : ap e = ap f ↔ e.2 = f.2 ∧ e.1 \ e.2 = f.1 \ f.2 := by
  constructor
  · intro h
    have h1 : e.2 = f.2 := by simpa [ap] using congrFun h ∅
    refine ⟨h1, ?_⟩
    have h2 := congrFun h univ
    ext x
    have := congrArg (x ∈ ·) h2
    simp only [ap, mem_union, mem_diff, mem_univ, true_and, h1] at this ⊢
    have := this.to_iff; tauto
  · rintro ⟨h1, h2⟩; funext E; ext x
    have h1 := Set.ext_iff.1 h1 x
    have h2 := Set.ext_iff.1 h2 x
    simp only [ap, mem_union, mem_diff] at *; tauto
/-- Order does not matter iff whatever one edit puts in and the other takes out, the other puts in too. -/
theorem commute_iff (e f : Edit ε) : (∀ E, ap f (ap e E) = ap e (ap f E)) ↔
    e.2 ∩ f.1 ⊆ f.2 ∧ f.2 ∩ e.1 ⊆ e.2 := by
  constructor
  · intro h
    have h := Set.ext_iff.1 (h ∅)
    simp only [ap, mem_union, mem_diff, mem_empty_iff_false, false_and, false_or] at h
    constructor
    · rintro x ⟨a, b⟩; have := h x; tauto
    · rintro x ⟨a, b⟩; have := h x; tauto
  · rintro ⟨h, k⟩ E; ext x
    have h := @h x; have k := @k x
    simp only [ap, mem_union, mem_diff, mem_inter_iff] at *; tauto

/-! ### What must be remembered -/
/-- MAIN 1. Alike from now on: the entries in which the two sets differ never make a difference, all taken together. -/
theorem alike_iff (A : Set ε → O) (E E' : Set ε) : Alike A E E' ↔ IdleSet A (symmDiff E E') := by
  constructor
  · intro h
    have key : ∀ F F', F \ F' ⊆ E \ E' → F' \ F ⊆ E' \ E → A F = A F' := by
      intro F F' h1 h2
      have := h [((F \ F' ∪ F' \ F)ᶜ, F ∩ F')]
      have e1 : run [((F \ F' ∪ F' \ F)ᶜ, F ∩ F')] E = F := by
        ext x; have h1 := @h1 x; have h2 := @h2 x
        simp only [run, ap, List.foldl, mem_union, mem_diff, mem_compl_iff, mem_inter_iff] at *; tauto
      have e2 : run [((F \ F' ∪ F' \ F)ᶜ, F ∩ F')] E' = F' := by
        ext x; have h1 := @h1 x; have h2 := @h2 x
        simp only [run, ap, List.foldl, mem_union, mem_diff, mem_compl_iff, mem_inter_iff] at *; tauto
      rwa [e1, e2] at this
    have up : ∀ F, A F = A (F ∪ symmDiff E E') := by
      intro F
      have a1 : A (F ∪ (E \ E')) = A F := key _ _ (by rintro x ⟨a | a, b⟩; exacts [absurd a b, a])
        (by rintro x ⟨a, b⟩; exact absurd (Or.inl a) b)
      have a2 : A (F ∪ (E \ E')) = A (F ∪ symmDiff E E') := key _ _
        (by rintro x ⟨a | a, b⟩; exacts [absurd (Or.inl a) b, absurd (Or.inr (Or.inl a)) b])
        (by rintro x ⟨a | a | a, b⟩
            exacts [absurd (Or.inl a) b, absurd (Or.inr a) b, a])
      exact a1.symm.trans a2
    intro F
    rw [up F, up (F \ _), diff_union_self]
  · intro h l
    obtain ⟨e, he⟩ := run_one l
    rw [he, he, h (ap e E), h (ap e E')]
    congr 1; ext x
    simp only [ap, mem_union, mem_diff, mem_symmDiff]; tauto

/-- One further edit always brings out a difference, if any sequence does. -/
theorem alike_one (A : Set ε → O) (E E' : Set ε) :
    Alike A E E' ↔ ∀ e : Edit ε, A (ap e E) = A (ap e E') :=
  ⟨fun h e => h [e], fun h l => by obtain ⟨e, he⟩ := run_one l; rw [he, he, h]⟩

theorem idle_iff (A : Set ε → O) (x : ε) : Idle A x ↔ IdleSet A {x} := by
  constructor
  · intro h F
    by_cases k : x ∈ F
    · simpa [insert_eq_of_mem k] using h F
    · rw [diff_singleton_eq_self k]
  · intro h F; rw [h (insert x F)]; congr 1; ext y; simp

theorem idleSet_mono {A : Set ε → O} {Y Z : Set ε} (h : IdleSet A Z) (k : Y ⊆ Z) : IdleSet A Y := fun F => by
  rw [h F, h (F \ Y)]; congr 1; ext x; have := @k x; simp only [mem_diff]; tauto
theorem idleSet_union {A : Set ε → O} {Y Z : Set ε} (h : IdleSet A Y) (k : IdleSet A Z) : IdleSet A (Y ∪ Z) :=
  fun F => by rw [h F, k (F \ Y), diff_diff]

/-- MAIN 2. For sets with finite difference it is enough to look at the entries one at a time. -/
theorem alike_iff_finite {A : Set ε → O} {E E' : Set ε} (hf : (symmDiff E E').Finite) :
    Alike A E E' ↔ ∀ x ∈ symmDiff E E', Idle A x := by
  rw [alike_iff]
  constructor
  · exact fun h x hx => (idle_iff A x).2 (idleSet_mono h (singleton_subset_iff.2 hx))
  · intro h
    have : ∀ s : Set ε, s.Finite → (∀ x ∈ s, Idle A x) → IdleSet A s := by
      intro s hs
      induction s, hs using Set.Finite.induction_on with
      | empty => intro _ F; simp
      | insert _ _ ih =>
        intro k; rw [insert_eq]
        exact idleSet_union ((idle_iff _ _).1 (k _ (mem_insert _ _))) (ih fun y hy => k y (mem_insert_of_mem _ hy))
    exact this _ hf h

/-- MAIN 3. The whole current set must be remembered iff no single entry is idle; there may be infinitely many. -/
theorem all_needed_iff (A : Set ε → O) : (∀ E E', Alike A E E' → E = E') ↔ ∀ x, ¬ Idle A x := by
  constructor
  · intro h x hx
    have : ({x} : Set ε) = ∅ := h _ _ ((alike_iff _ _ _).2 (by
      have : symmDiff ({x} : Set ε) ∅ = {x} := by simp [symmDiff_def]
      rw [this]; exact (idle_iff _ _).1 hx))
    exact singleton_ne_empty x this
  · intro h E E' k
    rw [alike_iff] at k
    by_contra ne
    obtain ⟨x, hx⟩ : (symmDiff E E').Nonempty := by
      rw [nonempty_iff_ne_empty]; intro c; exact ne (symmDiff_eq_bot.1 c)
    exact h x ((idle_iff _ _).2 (idleSet_mono k (singleton_subset_iff.2 hx)))

/-- With infinitely many differences one at a time is not enough: "infinitely many are current". -/
theorem finite_needed : let A : Set ℕ → Prop := Set.Infinite
    (∀ x, Idle A x) ∧ ¬ Alike A univ ∅ := by
  intro A
  refine ⟨fun x F => propext ?_, fun h => ?_⟩
  · refine not_congr ?_
    exact ⟨fun h => h.subset (diff_subset.trans (subset_insert _ _)),
      fun h => (h.insert x).subset (by intro y hy; by_cases k : y = x <;> simp_all)⟩
  · have : A univ = A ∅ := h []
    exact (this.mp infinite_univ) finite_empty

/-! ### Two lamps -/
section Lamps
variable {S : Type*}
abbrev Entry (S : Type*) := S × Bool
/-- which lamps are on -/
abbrev Lamps := Bool → Prop
def only (b : Bool) : Lamps := fun x => x = b
def Proper (l : Lamps) : Prop := ∃ b, l = only b
def Has (E : Set (Entry S)) (b : Bool) : Prop := ∃ s, (s, b) ∈ E
def display (E : Set (Entry S)) : Lamps := Has E
def Faithful (p : Set (Entry S) → Lamps) : Prop := ∀ E b, Has E b → ¬ Has E (!b) → p E = only b
open Classical in
/-- the rule `p(d, c)` -/
noncomputable def rule (d c : Bool) (E : Set (Entry S)) : Lamps :=
  if Has E true then (if Has E false then only c else only true) else if Has E false then only false else only d

theorem only_inj {a b : Bool} : only a = only b ↔ a = b :=
  ⟨fun h => (congrFun h a).mp rfl, fun h => h ▸ rfl⟩
theorem rule_faithful (d c : Bool) : Faithful (S := S) (rule d c) := by
  intro E b h k; cases b <;> simp_all [rule]
theorem rule_empty (d c : Bool) : rule d c (∅ : Set (Entry S)) = only d := by simp [rule, Has]
theorem rule_opposed (d c : Bool) {E : Set (Entry S)} (h : ∀ b, Has E b) : rule d c E = only c := by simp [rule, h]

theorem has_insert (E : Set (Entry S)) (s : S) (b x : Bool) : Has (insert (s, b) E) x ↔ x = b ∨ Has E x := by
  simp only [Has, mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ⟨-, h⟩ | h⟩; exacts [.inl h, .inr ⟨t, h⟩]
  · rintro (h | ⟨t, h⟩); exacts [⟨s, .inl ⟨rfl, h⟩⟩, ⟨t, .inr h⟩]

/-- The display is proper iff something is current and nothing opposed. -/
theorem proper_display (E : Set (Entry S)) : Proper (display E) ↔ ∃ b, Has E b ∧ ¬ Has E (!b) := by
  constructor
  · rintro ⟨b, h⟩
    refine ⟨b, (congrFun h b).mpr rfl, fun k => ?_⟩
    have := (congrFun h (!b)).mp k; cases b <;> simp [only] at this
  · rintro ⟨b, h, k⟩
    refine ⟨b, funext fun x => propext ?_⟩
    cases b <;> cases x <;> simp_all [display, only]

/-- MAIN 4. The display is proper exactly when all faithful rules agree. -/
theorem proper_iff_agree (E : Set (Entry S)) :
    Proper (display E) ↔ ∀ p p' : Set (Entry S) → Lamps, Faithful p → Faithful p' → p E = p' E := by
  rw [proper_display]
  constructor
  · rintro ⟨b, h, k⟩ p p' hp hp'; rw [hp E b h k, hp' E b h k]
  · intro h
    have h1 := h _ _ (rule_faithful true true) (rule_faithful false false)
    by_cases a : Has E true <;> by_cases b : Has E false
    · simp [rule, a, b, only_inj] at h1
    · exact ⟨true, a, b⟩
    · exact ⟨false, b, a⟩
    · simp [rule, a, b, only_inj] at h1

theorem has_single (s : S) (b x : Bool) : Has ({(s, b)} : Set (Entry S)) x ↔ x = b := by simp [Has]

/-- MAIN 5. Watching only whether the display is proper, one must remember every entry. -/
theorem proper_needs_all (E E' : Set (Entry S)) : Alike (fun E => Proper (display E)) E E' ↔ E = E' := by
  refine ⟨(all_needed_iff _).2 ?_ E E', by rintro rfl l; rfl⟩
  rintro ⟨s, b⟩ h
  have := (h ∅).mp ((proper_display _).2 ⟨b, by simp [has_single], by cases b <;> simp [has_single]⟩)
  obtain ⟨x, ⟨t, k⟩, -⟩ := (proper_display _).1 this
  simp at k

/-- MAIN 6. A faithful rule can only ignore entries of the value it shows when nothing is current. -/
theorem idle_value {p : Set (Entry S) → Lamps} (hp : Faithful p) {s : S} {b : Bool} (h : Idle p (s, b)) :
    p ∅ = only b := by
  have := h ∅
  rw [show (∅ : Set (Entry S)) \ {(s, b)} = ∅ by simp] at this
  rw [← this]; exact hp _ b ((has_insert _ _ _ _).2 (.inl rfl)) (by cases b <;> simp [has_insert, Has])

/-- So whatever the rule, the entries of one value are all needed. -/
theorem half_needed {p : Set (Entry S) → Lamps} (hp : Faithful p) :
    ∃ b, ∀ E E', Alike p E E' → ∀ s, (s, b) ∈ E ↔ (s, b) ∈ E' := by
  have : ∃ b, p ∅ ≠ only b := by
    by_contra c; push Not at c
    exact absurd (only_inj.1 ((c true).symm.trans (c false))) (by decide)
  obtain ⟨b, hb⟩ := this
  refine ⟨b, fun E E' h s => ?_⟩
  rw [alike_iff] at h
  by_contra c
  refine hb (idle_value hp (s := s) ((idle_iff _ _).2 (idleSet_mono h (singleton_subset_iff.2 ?_))))
  rw [mem_symmDiff]; tauto

/-- MAIN 7a. If the empty and the opposed case are treated alike, everything must be remembered. -/
theorem rule_same (d : Bool) (E E' : Set (Entry S)) : Alike (rule d d) E E' ↔ E = E' := by
  refine ⟨(all_needed_iff _).2 ?_ E E', by rintro rfl l; rfl⟩
  rintro ⟨s, b⟩ h
  have e := idle_value (rule_faithful d d) h
  rw [rule_empty, only_inj] at e; subst e
  have := h {(s, !d)}
  rw [rule_opposed d d (fun x => by rw [has_insert, has_single]; cases x <;> cases d <;> simp),
    diff_singleton_eq_self (by simp)] at this
  rw [rule_faithful d d {(s, !d)} (!d) (by simp [has_single]) (by simp [has_single]), only_inj] at this
  cases d <;> simp at this

theorem rule_diff (d : Bool) (E : Set (Entry S)) [Decidable (Has E (!d))] :
    rule d (!d) E = if Has E (!d) then only (!d) else only d := by
  classical
  cases d <;> by_cases a : Has E true <;> by_cases b : Has E false <;> simp [rule, a, b]

/-- MAIN 7b. If they are treated oppositely, exactly the entries against the default must be remembered. -/
theorem rule_opposite (d : Bool) (E E' : Set (Entry S)) :
    Alike (rule d !d) E E' ↔ ∀ s, (s, !d) ∈ E ↔ (s, !d) ∈ E' := by
  classical
  constructor
  · intro h s
    rw [alike_iff] at h
    by_contra c
    have := idle_value (rule_faithful d (!d)) (s := s) (b := !d) ((idle_iff _ _).2 (idleSet_mono h
      (singleton_subset_iff.2 (by rw [mem_symmDiff]; tauto))))
    rw [rule_empty, only_inj] at this; cases d <;> simp at this
  · intro h
    rw [alike_one]
    intro e
    have : Has (ap e E) (!d) ↔ Has (ap e E') (!d) := exists_congr fun s => by
      have := h s; simp only [ap, mem_union, mem_diff]; tauto
    rw [rule_diff, rule_diff]; simp only [this]

/-- MAIN 8. These two rules are the only faithful ones that can ignore all entries of a value. -/
theorem least_iff [Nonempty S] {p : Set (Entry S) → Lamps} (hp : Faithful p) (d : Bool) :
    (∀ E E', Alike p E E' ↔ ∀ s, (s, !d) ∈ E ↔ (s, !d) ∈ E') ↔ p = rule d !d := by
  classical
  constructor
  · intro h
    obtain ⟨s0⟩ := ‹Nonempty S›
    have key : ∀ E, p E = p (E ∩ {x | x.2 = !d}) := fun E => (h _ _).2 (fun s => by simp) []
    have e0 : p ∅ = only d := by
      have := key {(s0, d)}
      rw [hp {(s0, d)} d (by simp [has_single]) (by simp [has_single])] at this
      rw [this]; congr 1; ext ⟨s, b⟩; cases b <;> cases d <;> simp
    funext E
    rw [rule_diff, key]
    split_ifs with k
    · obtain ⟨s, hs⟩ := k
      exact hp _ _ ⟨s, hs, rfl⟩ (by rintro ⟨t, -, ht⟩; cases d <;> simp at ht)
    · rw [← e0]; congr 1; ext ⟨s, b⟩
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, rfl⟩; exact k ⟨s, h1⟩
  · rintro rfl; exact rule_opposite d

/-! ### The direct arrangement -/
inductive Act | accept (b : Bool) | takeBack (b : Bool)
def act (d : Bool) : Act → Lamps → Lamps
  | .accept b, _ => only b
  | .takeBack b, l => fun x => (l x ∧ x ≠ b) ∨ ((∀ y, ¬ (l y ∧ y ≠ b)) ∧ x = d)
theorem act_only (d a b : Bool) : act d (.takeBack b) (only a) = only (if a = b then d else a) := by
  funext x; cases a <;> cases b <;> cases d <;> cases x <;> simp [act, only]
/-- One lamp stays on. -/
theorem act_proper (d : Bool) (l : List Act) {x : Lamps} (h : Proper x) :
    Proper (l.foldl (fun x a => act d a x) x) := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih =>
    refine ih ?_
    obtain ⟨b, rfl⟩ := h
    cases a with
    | accept c => exact ⟨c, rfl⟩
    | takeBack c => exact ⟨_, act_only _ _ _⟩

/-- entries as acts: `s` says or withdraws `b` -/
def said (s : S) : Act → Edit (Entry S)
  | .accept b => (∅, {(s, b)})
  | .takeBack b => ({(s, b)}, ∅)
/-- MAIN 9. With a single speaker already, no conclusion from the current set agrees with the direct arrangement. -/
theorem direct_no_rule (d : Bool) (s : S) : ¬ ∃ p : Set (Entry S) → Lamps, ∀ l : List Act,
    p (run (l.map (said s)) ∅) = l.foldl (fun x a => act d a x) (only d) := by
  rintro ⟨p, h⟩
  have h1 := h [.accept true, .accept false]
  have h2 := h [.accept false, .accept true]
  have : run ([Act.accept true, .accept false].map (said s)) ∅ = run ([Act.accept false, .accept true].map (said s)) ∅ := by
    simp [run, ap, said, pair_comm]
  rw [this, h2] at h1
  exact absurd (only_inj.1 h1) (by decide)

/-- accepting clears everything else; taking back `b` clears all entries for `b` -/
def replacing : S × Act → Edit (Entry S)
  | (s, .accept b) => (univ, {(s, b)})
  | (_, .takeBack b) => ({x | x.2 = b}, ∅)
/-- MAIN 10. The direct arrangement is what every faithful rule with default `d` shows when each step clears
that much, whoever speaks. -/
theorem direct_is_replacing (d : Bool) {p : Set (Entry S) → Lamps} (hp : Faithful p) (h0 : p ∅ = only d)
    (l : List (S × Act)) :
    (l.map Prod.snd).foldl (fun x a => act d a x) (only d) = p (run (l.map replacing) ∅) := by
  have gen : ∀ (l : List (S × Act)) (E : Set (Entry S)), (E = ∅ ∨ ∃ s b, E = {(s, b)}) →
      (l.map Prod.snd).foldl (fun x a => act d a x) (p E) = p (run (l.map replacing) E) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro E hE
      have single : ∀ s b, p {(s, b)} = only b := fun s b =>
        hp _ b (by simp [has_single]) (by simp [has_single])
      have step : act d a.2 (p E) = p (ap (replacing a) E) ∧
          (ap (replacing a) E = ∅ ∨ ∃ s b, ap (replacing a) E = {(s, b)}) := by
        obtain ⟨s, c | c⟩ := a
        · have : ap (replacing (s, Act.accept c)) E = {(s, c)} := by simp [ap, replacing]
          rw [this, single]; exact ⟨rfl, .inr ⟨_, _, rfl⟩⟩
        · obtain rfl | ⟨t, b, rfl⟩ := hE
          · have : ap (replacing (s, Act.takeBack c)) ∅ = (∅ : Set (Entry S)) := by simp [ap, replacing]
            rw [this, h0, act_only]; exact ⟨by simp, .inl rfl⟩
          · by_cases k : b = c
            · subst k
              have : ap (replacing (s, Act.takeBack b)) {(t, b)} = (∅ : Set (Entry S)) := by
                ext x; simp only [ap, replacing, mem_union, mem_diff, mem_singleton_iff, mem_setOf_eq,
                  mem_empty_iff_false, or_false, iff_false]
                rintro ⟨rfl, k⟩; exact k rfl
              rw [this, single, act_only, h0]; exact ⟨by simp, .inl rfl⟩
            · have : ap (replacing (s, Act.takeBack c)) {(t, b)} = ({(t, b)} : Set (Entry S)) := by
                ext x; simp only [ap, replacing, mem_union, mem_diff, mem_singleton_iff, mem_setOf_eq,
                  mem_empty_iff_false, or_false, and_iff_left_iff_imp]
                rintro rfl; exact k
              rw [this, single, act_only]; exact ⟨by simp [k], .inr ⟨_, _, rfl⟩⟩
      simp only [List.map_cons, List.foldl_cons, step.1]
      exact ih _ step.2
  rw [← h0]; exact gen l ∅ (.inl rfl)
end Lamps
end F4
open F4
#print axioms ap_ap
#print axioms run_one
#print axioms ap_eq_iff
#print axioms commute_iff
#print axioms alike_iff
#print axioms alike_one
#print axioms alike_iff_finite
#print axioms all_needed_iff
#print axioms finite_needed
#print axioms rule_faithful
#print axioms proper_display
#print axioms proper_iff_agree
#print axioms proper_needs_all
#print axioms idle_value
#print axioms half_needed
#print axioms rule_same
#print axioms rule_opposite
#print axioms least_iff
#print axioms act_proper
#print axioms direct_no_rule
#print axioms direct_is_replacing
