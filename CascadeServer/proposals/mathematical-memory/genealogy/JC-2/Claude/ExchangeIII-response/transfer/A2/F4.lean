import Mathlib
open Set
namespace F4
variable {T O : Type*}

def edit (E : Set T) (p : Set T × Set T) : Set T := (E \ p.1) ∪ p.2
def Alike (A : Set T → O) (E E' : Set T) : Prop :=
  ∀ l : List (Set T × Set T), A (l.foldl edit E) = A (l.foldl edit E')
/-- adding entries from `N` never matters to `A` -/
def Idle (A : Set T → O) (N : Set T) : Prop := ∀ C Δ, Δ ⊆ N → A (C ∪ Δ) = A C

theorem edit_edit (E D B D' B' : Set T) :
    edit (edit E (D, B)) (D', B') = edit E (D ∪ D', (B \ D') ∪ B') := by
  ext x; simp only [edit, mem_union, mem_sdiff]; tauto

theorem foldl_edit (l : List (Set T × Set T)) : ∃ D B, ∀ E, l.foldl edit E = edit E (D, B) := by
  induction l with
  | nil => exact ⟨∅, ∅, fun E => by simp [edit]⟩
  | cons p l ih =>
    obtain ⟨D, B, h⟩ := ih
    exact ⟨_, _, fun E => by rw [List.foldl_cons, h]; exact edit_edit E p.1 p.2 D B⟩

theorem alike_iff_one (A : Set T → O) (E E' : Set T) :
    Alike A E E' ↔ ∀ D B, A ((E \ D) ∪ B) = A ((E' \ D) ∪ B) := by
  constructor
  · intro h D B; exact h [(D, B)]
  · intro h l
    obtain ⟨D, B, hl⟩ := foldl_edit l
    rw [hl, hl]; exact h D B

theorem alike_iff (A : Set T → O) (E E' : Set T) :
    Alike A E E' ↔ Idle A ((E \ E') ∪ (E' \ E)) := by
  rw [alike_iff_one]
  constructor
  · intro h
    have half : ∀ F F' : Set T, (∀ D B, A ((F \ D) ∪ B) = A ((F' \ D) ∪ B)) →
        ∀ C Δ, Δ ⊆ F \ F' → A (C ∪ Δ) = A C := by
      intro F F' h C Δ hΔ
      have := h Δᶜ C
      have e1 : (F \ Δᶜ) ∪ C = C ∪ Δ := by
        ext x; have := @hΔ x; simp only [mem_union, mem_sdiff, mem_compl_iff] at *; tauto
      have e2 : (F' \ Δᶜ) ∪ C = C := by
        ext x; have := @hΔ x; simp only [mem_union, mem_sdiff, mem_compl_iff] at *; tauto
      rwa [e1, e2] at this
    intro C Δ hΔ
    have e : C ∪ Δ = (C ∪ (Δ ∩ (E \ E'))) ∪ (Δ ∩ (E' \ E)) := by
      ext x; have := @hΔ x; simp only [mem_union, mem_sdiff, mem_inter_iff] at *; tauto
    rw [e, half E' E (fun D B => (h D B).symm) _ _ inter_subset_right,
      half E E' h _ _ inter_subset_right]
  · intro h D B
    have e1 : (E \ D) ∪ B = (((E ∩ E') \ D) ∪ B) ∪ ((E \ E') \ D) := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
    have e2 : (E' \ D) ∪ B = (((E ∩ E') \ D) ∪ B) ∪ ((E' \ E) \ D) := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
    rw [e1, e2, h _ _ (sdiff_subset.trans subset_union_left),
      h _ _ (sdiff_subset.trans subset_union_right)]

theorem Idle.mono {A : Set T → O} {N N' : Set T} (h : Idle A N) (hs : N' ⊆ N) : Idle A N' :=
  fun C Δ hΔ => h C Δ (hΔ.trans hs)

theorem idle_union_iff (A : Set T → O) (N N' : Set T) :
    Idle A (N ∪ N') ↔ Idle A N ∧ Idle A N' := by
  refine ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun ⟨h, h'⟩ C Δ hΔ => ?_⟩
  have e : C ∪ Δ = (C ∪ (Δ ∩ N)) ∪ (Δ ∩ N') := by
    ext x; have := @hΔ x; simp only [mem_union, mem_inter_iff] at *; tauto
  rw [e, h' _ _ inter_subset_right, h _ _ inter_subset_right]

theorem idle_singleton_iff (A : Set T → O) (x : T) :
    Idle A {x} ↔ ∀ C, A (insert x C) = A C := by
  constructor
  · intro h C; rw [← h C {x} subset_rfl, union_singleton]
  · intro h C Δ hΔ
    rcases subset_singleton_iff_eq.1 hΔ with rfl | rfl
    · simp
    · rw [union_singleton, h]

theorem idle_finite {A : Set T → O} {N : Set T} (hN : N.Finite) (h : ∀ x ∈ N, Idle A {x}) :
    Idle A N := by
  induction N, hN using Set.Finite.induction_on with
  | empty => intro C Δ hΔ; simp [subset_empty_iff.1 hΔ]
  | insert _ _ ih =>
    rw [insert_eq, idle_union_iff]
    exact ⟨h _ (mem_insert _ _), ih fun x hx => h x (mem_insert_of_mem _ hx)⟩

/-- finite likeness is decided entry by entry; infinite likeness is not -/
theorem infinite_fails : (∀ x : ℕ, Idle (fun E : Set ℕ => E.Infinite) {x}) ∧
    ¬ Alike (fun E : Set ℕ => E.Infinite) ∅ univ := by
  constructor
  · intro x
    rw [idle_singleton_iff]
    intro C; simp only [Set.Infinite, Set.finite_insert]
  · intro h
    have := h []
    simp [Set.infinite_univ] at this

theorem remember_all_iff (A : Set T → O) :
    (∀ E E', Alike A E E' → E = E') ↔ ∀ x, ∃ C, A (insert x C) ≠ A C := by
  constructor
  · intro h x
    by_contra hc
    push Not at hc
    have := h {x} ∅ ((alike_iff A _ _).2 (by simpa using (idle_singleton_iff A x).2 hc))
    simp at this
  · intro h E E' ha
    rw [alike_iff, idle_union_iff] at ha
    have key : ∀ N : Set T, Idle A N → N = ∅ := by
      intro N hN
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨C, hC⟩ := h x
      exact hC ((idle_singleton_iff A x).1 (hN.mono (singleton_subset_iff.2 hx)) C)
    exact Subset.antisymm (sdiff_eq_empty.1 (key _ ha.1)) (sdiff_eq_empty.1 (key _ ha.2))

/-! lamps -/
variable {S : Type*}
def Has (E : Set (S × Bool)) (b : Bool) : Prop := ∃ s, (s, b) ∈ E
abbrev Lamps := Bool → Bool
def only (b : Bool) : Lamps := fun x => x == b
def Proper (v : Lamps) : Prop := ∃! b, v b = true
open Classical in
noncomputable def display (E : Set (S × Bool)) : Lamps := fun b => decide (Has E b)
def Shown (E : Set (S × Bool)) : Prop := Proper (display E)
open Classical in
noncomputable def rule (d c : Bool) (E : Set (S × Bool)) : Lamps :=
  if Has E true ∧ Has E false then only c else if Has E true then only true
  else if Has E false then only false else only d
def Faithful (p : Set (S × Bool) → Lamps) : Prop :=
  ∀ E b, E.Nonempty → (∀ e ∈ E, e.2 = b) → p E = only b

theorem only_inj {a b : Bool} : only a = only b ↔ a = b := by
  cases a <;> cases b <;> simp [only, funext_iff]
theorem has_union (E B : Set (S × Bool)) (b : Bool) : Has (E ∪ B) b ↔ Has E b ∨ Has B b := by
  simp [Has, exists_or]
theorem has_empty (b : Bool) : ¬ Has (∅ : Set (S × Bool)) b := by simp [Has]
theorem has_insert (s : S) (a : Bool) (E : Set (S × Bool)) (b : Bool) :
    Has (insert (s, a) E) b ↔ b = a ∨ Has E b := by
  simp only [Has, mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨_, h⟩ | h⟩
    · exact .inl h
    · exact .inr ⟨x, h⟩
  · rintro (rfl | ⟨x, h⟩)
    · exact ⟨s, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨x, .inr h⟩

theorem has_single (s : S) (a b : Bool) : Has {(s, a)} b ↔ b = a := by
  rw [← insert_empty_eq, has_insert]; simp [has_empty]

theorem shown_iff (E : Set (S × Bool)) : Shown E ↔ ¬ (Has E true ↔ Has E false) := by
  by_cases h1 : Has E true <;> by_cases h2 : Has E false <;>
    simp [Shown, Proper, display, ExistsUnique, h1, h2]

theorem rule_faithful (d c : Bool) : Faithful (rule d c : Set (S × Bool) → Lamps) := by
  intro E b ⟨⟨s, a⟩, he⟩ h
  obtain rfl : a = b := h _ he
  have h1 : Has E a := ⟨s, he⟩
  have h2 : ¬ Has E (!a) := fun ⟨t, ht⟩ => by have := h _ ht; cases a <;> simp at this
  cases a <;> simp_all [rule]

theorem rule_only (d c : Bool) (E : Set (S × Bool)) : ∃ b, rule d c E = only b := by
  unfold rule; split_ifs <;> exact ⟨_, rfl⟩

theorem rule_both {d c : Bool} {E : Set (S × Bool)} (b : Bool) (h : Has E b) (h' : Has E (!b)) :
    rule d c E = only c := by
  have : Has E true ∧ Has E false := by cases b <;> simp_all
  exact ite_eq_left this
theorem rule_one {d c b : Bool} {E : Set (S × Bool)} (h : Has E b) (h' : ¬ Has E (!b)) :
    rule d c E = only b := by cases b <;> simp_all [rule]
theorem rule_none {d c : Bool} {E : Set (S × Bool)} (b : Bool) (h : ¬ Has E b) (h' : ¬ Has E (!b)) :
    rule d c E = only d := by cases b <;> simp_all [rule]
theorem rule_congr {d c : Bool} {E E' : Set (S × Bool)} (h : ∀ b, Has E b ↔ Has E' b) :
    rule d c E = rule d c E' := by
  have h1 := h true
  have h2 := h false
  by_cases a : Has E true <;> by_cases b : Has E false <;> simp_all [rule]
theorem rule_same_has {d : Bool} {E : Set (S × Bool)} (h : Has E d) : rule d d E = only d := by
  by_cases h' : Has E (!d)
  · exact rule_both d h h'
  · exact rule_one h h'

theorem display_remembers (E E' : Set (S × Bool)) : Alike Shown E E' ↔ E = E' := by
  refine ⟨(remember_all_iff _).2 ?_ E E', fun h _ => h ▸ rfl⟩
  rintro ⟨s, b⟩
  refine ⟨∅, ?_⟩
  simp only [ne_eq, eq_iff_iff, shown_iff, has_insert, has_empty]
  cases b <;> simp

theorem rule_same_remembers (d : Bool) (E E' : Set (S × Bool)) :
    Alike (rule d d) E E' ↔ E = E' := by
  refine ⟨(remember_all_iff _).2 ?_ E E', fun h _ => h ▸ rfl⟩
  rintro ⟨s, b⟩
  by_cases hb : b = d
  · subst hb
    refine ⟨insert (s, !b) ∅, ?_⟩
    rw [rule_same_has ((has_insert _ _ _ _).2 (.inl rfl)),
      rule_one (b := !b) ((has_insert _ _ _ _).2 (.inl rfl)) (by rw [has_insert]; simp [has_empty]),
      Ne, only_inj]
    simp
  · refine ⟨∅, ?_⟩
    rw [rule_one (b := b) ((has_insert _ _ _ _).2 (.inl rfl)) (by rw [has_insert]; simp [has_empty]),
      rule_none b (has_empty _) (has_empty _), Ne, only_inj]
    exact hb

theorem rule_opp_eq (d : Bool) (E : Set (S × Bool)) [Decidable (Has E (!d))] :
    rule d (!d) E = if Has E (!d) then only (!d) else only d := by
  cases d <;> by_cases h1 : Has E true <;> by_cases h2 : Has E false <;> simp_all [rule]

/-- among faithful rules, entries for `d` can be forgotten under `rule d (!d)` only -/
theorem forget_iff [Nonempty S] {p : Set (S × Bool) → Lamps} (hp : Faithful p) (d : Bool) :
    Idle p {e | e.2 = d} ↔ p = rule d (!d) := by
  classical
  constructor
  · intro h
    funext E
    rw [rule_opp_eq]
    have e : E = {e ∈ E | e.2 = !d} ∪ {e ∈ E | e.2 = d} := by
      ext ⟨s, b⟩; cases b <;> cases d <;> simp
    rw [e, h {e ∈ E | e.2 = !d} {e ∈ E | e.2 = d} (fun x hx => hx.2), ← e]
    split_ifs with hE
    · obtain ⟨s, hs⟩ := hE
      exact hp _ _ ⟨_, hs, rfl⟩ fun x hx => hx.2
    · have : {e ∈ E | e.2 = !d} = ∅ := by
        ext ⟨s, b⟩
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, rfl⟩; exact hE ⟨s, h1⟩
      rw [this]
      obtain ⟨s⟩ := ‹Nonempty S›
      rw [← h ∅ {(s, d)} (by simp)]
      exact hp _ _ (by simp) (by simp)
  · rintro rfl C Δ hΔ
    have : Has (C ∪ Δ) (!d) ↔ Has C (!d) := by
      rw [has_union, or_iff_left]
      rintro ⟨s, hs⟩
      have := hΔ hs
      cases d <;> simp at this
    rw [rule_opp_eq, rule_opp_eq]; simp only [this]

theorem rule_opp_remembers (d : Bool) (E E' : Set (S × Bool)) :
    Alike (rule d (!d)) E E' ↔ ∀ s, (s, !d) ∈ E ↔ (s, !d) ∈ E' := by
  rw [alike_iff]
  constructor
  · intro h s
    by_contra hc
    have hm : (s, !d) ∈ (E \ E') ∪ (E' \ E) := by simp only [mem_union, mem_sdiff]; tauto
    have := (idle_singleton_iff _ _).1 (h.mono (singleton_subset_iff.2 hm)) ∅
    rw [rule_one (b := !d) ((has_insert _ _ _ _).2 (.inl rfl)) (by rw [has_insert]; simp [has_empty]),
      rule_none d (has_empty _) (has_empty _), only_inj] at this
    simp at this
  · intro h
    rcases isEmpty_or_nonempty S with hS | hS
    · intro C Δ _
      rw [Subsingleton.elim (C ∪ Δ) C]
    · refine Idle.mono ((forget_iff (rule_faithful d (!d)) d).2 rfl) ?_
      rintro ⟨s, b⟩ hx
      have := h s
      by_contra hb
      have hb' : b = !d := by cases b <;> cases d <;> simp_all
      subst hb'
      simp only [mem_union, mem_sdiff] at hx; tauto

/-- alike when entries are only ever added -/
def AlikeAdd (A : Set T → O) (E E' : Set T) : Prop :=
  ∀ l : List (Set T), A (l.foldl (· ∪ ·) E) = A (l.foldl (· ∪ ·) E')

theorem alikeAdd_iff (A : Set T → O) (E E' : Set T) :
    AlikeAdd A E E' ↔ ∀ B, A (E ∪ B) = A (E' ∪ B) := by
  constructor
  · intro h B; exact h [B]
  · intro h l
    have : ∀ l : List (Set T), ∃ B, ∀ E, l.foldl (· ∪ ·) E = E ∪ B := by
      intro l
      induction l with
      | nil => exact ⟨∅, by simp⟩
      | cons p l ih =>
        obtain ⟨B, hB⟩ := ih
        exact ⟨p ∪ B, fun E => by rw [List.foldl_cons, hB, union_assoc]⟩
    obtain ⟨B, hB⟩ := this l
    rw [hB, hB]; exact h B

theorem add_display [Nonempty S] (E E' : Set (S × Bool)) :
    AlikeAdd Shown E E' ↔ ∀ b, Has E b ↔ Has E' b := by
  rw [alikeAdd_iff]
  simp only [eq_iff_iff, shown_iff, has_union]
  constructor
  · intro h
    obtain ⟨s⟩ := ‹Nonempty S›
    have h0 := h ∅
    have h1 := h {(s, true)}
    have h2 := h {(s, false)}
    simp only [has_single, has_empty] at h0 h1 h2
    rintro (_ | _) <;> simp at h0 h1 h2 <;> tauto
  · intro h B; simp only [h]

theorem add_rule_opp (d : Bool) (E E' : Set (S × Bool)) :
    AlikeAdd (rule d (!d)) E E' ↔ (Has E (!d) ↔ Has E' (!d)) := by
  classical
  rw [alikeAdd_iff]
  simp only [rule_opp_eq, has_union]
  constructor
  · intro h
    have := h ∅
    by_cases h1 : Has E (!d) <;> by_cases h2 : Has E' (!d) <;> cases d <;>
      simp_all [has_empty, only_inj]
  · intro h B; simp only [h]

theorem add_rule_same (d : Bool) (E E' : Set (S × Bool)) :
    AlikeAdd (rule d d) E E' ↔
      (Has E d ↔ Has E' d) ∧ (¬ Has E d → (Has E (!d) ↔ Has E' (!d))) := by
  rw [alikeAdd_iff]
  constructor
  · intro h
    have key : ∀ F F' : Set (S × Bool), (∀ B, rule d d (F ∪ B) = rule d d (F' ∪ B)) →
        Has F d → Has F' d := by
      intro F F' h ⟨s, hs⟩
      have hF : Has F d := ⟨s, hs⟩
      have := h {(s, !d)}
      by_contra hF'
      rw [rule_same_has ((has_union _ _ _).2 (.inl hF)),
        rule_one (b := !d) ((has_union _ _ _).2 (.inr ((has_single _ _ _).2 rfl)))
          (by rw [has_union, has_single]; simp [hF']), only_inj] at this
      simp at this
    refine ⟨⟨key E E' h, key E' E fun B => (h B).symm⟩, fun hn => ?_⟩
    have hn' : ¬ Has E' d := fun h' => hn (key E' E (fun B => (h B).symm) h')
    have h0 := h ∅
    rw [union_empty, union_empty] at h0
    by_cases h1 : Has E (!d) <;> by_cases h2 : Has E' (!d)
    · simp [h1, h2]
    · rw [rule_one h1 (by simpa using hn), rule_none d hn' h2, only_inj] at h0
      simp at h0
    · rw [rule_one h2 (by simpa using hn'), rule_none d hn h1, only_inj] at h0
      simp at h0
    · simp [h1, h2]
  · rintro ⟨h1, h2⟩ B
    by_cases hd : Has E d
    · rw [rule_same_has ((has_union _ _ _).2 (.inl hd)),
        rule_same_has ((has_union _ _ _).2 (.inl (h1.1 hd)))]
    · refine rule_congr fun b => ?_
      rw [has_union, has_union]
      have h2 := h2 hd
      have : Has E b ↔ Has E' b := by
        cases b <;> cases d <;> simp only [Bool.not_true, Bool.not_false] at h2 <;> assumption
      rw [this]

/-! keeping only the lamps -/
open Classical in
noncomputable def takeBack (d b : Bool) (v : Lamps) : Lamps :=
  if Function.update v b false = (fun _ => false) then only d else Function.update v b false

theorem takeBack_only (d b x : Bool) : takeBack d b (only x) = if x = b then only d else only x := by
  unfold takeBack
  cases b <;> cases x <;> simp [only, funext_iff]

/-- accepting without clearing: agreement after one step -/
theorem accept_agrees_iff (d c b : Bool) (s : S) (E : Set (S × Bool)) :
    only b = rule d c (insert (s, b) E) ↔ ¬ Has E (!b) ∨ c = b := by
  by_cases h : Has E (!b) <;> cases b <;> cases c <;> simp_all [rule, has_insert, only_inj]

theorem has_clear (E : Set (S × Bool)) (a b : Bool) :
    Has (E \ {e | e.2 = a}) b ↔ Has E b ∧ b ≠ a := by simp [Has]

theorem takeBack_agrees_iff (d c b : Bool) (E : Set (S × Bool)) :
    takeBack d b (rule d c E) = rule d c (E \ {e | e.2 = b}) ↔
      ¬ (Has E true ∧ Has E false) ∨ c = !b ∨ d = !b := by
  by_cases h1 : Has E true <;> by_cases h2 : Has E false <;> cases b <;> cases c <;> cases d <;>
    simp [rule, has_clear, h1, h2, takeBack_only, only_inj]

/-- no function of the current set follows the lamps when accepted entries pile up -/
theorem no_rule_follows [Nonempty S] (v : Lamps) : ¬ ∃ p : Set (S × Bool) → Lamps,
    ∀ l : List (S × Bool), l.foldl (fun _ e => only e.2) v = p {e | e ∈ l} := by
  rintro ⟨p, h⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  have h1 := h [(s, true), (s, false)]
  have h2 := h [(s, false), (s, true)]
  have e : {e | e ∈ [(s, true), (s, false)]} = {e | e ∈ [(s, false), (s, true)]} := by
    ext x; simp [or_comm]
  rw [e, ← h2] at h1
  simp [only_inj] at h1

/-- `inl (s, b)`: accept `b` from `s`; `inr b`: take back `b` -/
noncomputable def lampStep (d : Bool) (v : Lamps) : (S × Bool) ⊕ Bool → Lamps
  | .inl e => only e.2
  | .inr b => takeBack d b v
/-- accepting `b` removes every opposite entry; taking back `b` removes every entry for `b` -/
def clearStep (E : Set (S × Bool)) : (S × Bool) ⊕ Bool → Set (S × Bool)
  | .inl e => edit E ({x | x.2 = !e.2}, {e})
  | .inr b => edit E ({x | x.2 = b}, ∅)

theorem clearing_follows (d c : Bool) (l : List ((S × Bool) ⊕ Bool)) :
    ∀ E : Set (S × Bool), ¬ (Has E true ∧ Has E false) →
      l.foldl (lampStep d) (rule d c E) = rule d c (l.foldl clearStep E) ∧
        ¬ (Has (l.foldl clearStep E) true ∧ Has (l.foldl clearStep E) false) := by
  induction l with
  | nil => intro E h; exact ⟨rfl, h⟩
  | cons x l ih =>
    intro E h
    have step : lampStep d (rule d c E) x = rule d c (clearStep E x) ∧
        ¬ (Has (clearStep E x) true ∧ Has (clearStep E x) false) := by
      rcases x with ⟨s, b⟩ | b
      · have hu : clearStep E (.inl (s, b)) = insert (s, b) (E \ {x | x.2 = !b}) := by
          simp [clearStep, edit]
        rw [hu]
        refine ⟨(accept_agrees_iff d c b s _).2 (.inl (by simp [has_clear])), ?_⟩
        cases b <;> simp [has_insert, has_clear]
      · have hu : clearStep E (.inr b) = E \ {x | x.2 = b} := by simp [clearStep, edit]
        rw [hu]
        refine ⟨(takeBack_agrees_iff d c b E).2 (.inl h), ?_⟩
        cases b <;> simp [has_clear]
    rw [List.foldl_cons, List.foldl_cons, step.1]
    exact ih _ step.2

#print axioms edit_edit
#print axioms alike_iff_one
#print axioms alike_iff
#print axioms idle_union_iff
#print axioms idle_finite
#print axioms infinite_fails
#print axioms remember_all_iff
#print axioms rule_faithful
#print axioms display_remembers
#print axioms rule_same_remembers
#print axioms rule_opp_remembers
#print axioms forget_iff
#print axioms add_display
#print axioms add_rule_opp
#print axioms add_rule_same
#print axioms accept_agrees_iff
#print axioms takeBack_agrees_iff
#print axioms no_rule_follows
#print axioms clearing_follows
end F4
