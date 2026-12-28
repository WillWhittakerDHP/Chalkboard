import Mathlib
set_option autoImplicit false
namespace F2
open Relation
variable {X Y V B : Type*}

def Occurs (R : X → Y → Prop) (x : X) : Prop := ∃ y, R x y
def MarksSettle (R : X → Y → Prop) (q : X → B) : Prop := ∀ x x' y, R x y → R x' y → q x = q x'
def SummarySettles (s : X → V) (R : X → Y → Prop) (q : X → B) : Prop :=
  ∀ x x', Occurs R x → Occurs R x' → s x = s x' → q x = q x'
def Carries (s : X → V) (R : X → Y → Prop) (q : X → B) : Prop := MarksSettle R q → SummarySettles s R q
/-- joined by a finite chain of cases, neighbours sharing a mark -/
def Linked (R : X → Y → Prop) : X → X → Prop := EqvGen fun x x' => ∃ y, R x y ∧ R x' y
def trim (R : X → Y → Prop) (A : Set X) (C : Set Y) : X → Y → Prop := fun x y => R x y ∧ x ∈ A ∧ y ∈ C
def Matched (s : X → V) (t : Y → V) (R : X → Y → Prop) : Prop := ∀ x y, R x y → s x = t y

theorem settle_linked {R : X → Y → Prop} {q : X → B} (h : MarksSettle R q) {x x' : X} (l : Linked R x x') :
    q x = q x' := by
  induction l with
  | rel x y h' => obtain ⟨m, h1, h2⟩ := h'; exact h _ _ m h1 h2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

/-- MAIN 1. Every question carries over iff occurring cases with one summary are always linked. -/
theorem all_carry_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ q : X → B, Carries s R q) ↔ ∀ x x', Occurs R x → Occurs R x' → s x = s x' → Linked R x x' := by
  classical
  obtain ⟨a, b, ab⟩ := exists_pair_ne B
  constructor
  · intro h x x' hx hx' e
    by_contra n
    have := h (fun z => if Linked R x z then a else b) (fun u u' y h1 h2 => by
      have : Linked R x u ↔ Linked R x u' :=
        ⟨fun k => .trans _ _ _ k (.rel _ _ ⟨y, h1, h2⟩), fun k => .trans _ _ _ k (.rel _ _ ⟨y, h2, h1⟩)⟩
      simp only [this]) x x' hx hx' e
    simp only [show Linked R x x from .refl _, n, ite_true, ite_false] at this
    exact ab this
  · exact fun h q m x x' hx hx' e => settle_linked m (h x x' hx hx' e)

/-- For a matched pair: iff the summary classes of occurring cases are exactly the linked ones. -/
theorem all_carry_matched [Nontrivial B] {s : X → V} {t : Y → V} {R : X → Y → Prop} (m : Matched s t R) :
    (∀ q : X → B, Carries s R q) ↔ ∀ x x', Occurs R x → Occurs R x' → (s x = s x' ↔ Linked R x x') := by
  rw [all_carry_iff]
  exact ⟨fun h x x' a b => ⟨h x x' a b, settle_linked (q := s) fun u u' y h1 h2 => (m u y h1).trans (m u' y h2).symm⟩,
    fun h x x' a b => (h x x' a b).1⟩

/-! ### Trimming -/
def Nested (R : X → Y → Prop) (x x' : X) : Prop := (∀ y, R x y → R x' y) ∨ ∀ y, R x' y → R x y

/-- MAIN 2. One question carries over after every trimming iff cases that occur, have one summary and get different answers
have nested sets of marks. -/
theorem trim_iff (s : X → V) (R : X → Y → Prop) (q : X → B) :
    (∀ A C, Carries s (trim R A C) q) ↔
      ∀ x x', Occurs R x → Occurs R x' → s x = s x' → q x ≠ q x' → Nested R x x' := by
  constructor
  · intro h x x' _ _ e ne
    by_contra n; unfold Nested at n; push Not at n
    obtain ⟨⟨y, h1, h2⟩, ⟨y', h3, h4⟩⟩ := n
    refine ne (h {x, x'} {y, y'} ?_ x x' ⟨y, h1, .inl rfl, .inl rfl⟩ ⟨y', h3, .inr rfl, .inr rfl⟩ e)
    rintro u u' m ⟨a, hu, hm⟩ ⟨b, hu', -⟩
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> rcases hm with rfl | rfl <;>
      first | rfl | exact absurd a ‹_› | exact absurd b ‹_›
  · rintro h A C m x x' ⟨y, h1, h2, h3⟩ ⟨y', h1', h2', h3'⟩ e
    by_contra ne
    rcases h x x' ⟨y, h1⟩ ⟨y', h1'⟩ e ne with k | k
    · exact ne (m x x' y ⟨h1, h2, h3⟩ ⟨k y h1, h2', h3⟩)
    · exact ne (m x x' y' ⟨k y' h1', h2, h3'⟩ ⟨h1', h2', h3'⟩)

theorem Nested.symm {R : X → Y → Prop} {x x' : X} (h : Nested R x x') : Nested R x' x := Or.symm h

/-- all questions, all trimmings -/
theorem trim_all_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ q : X → B, ∀ A C, Carries s (trim R A C) q) ↔
      ∀ x x', Occurs R x → Occurs R x' → s x = s x' → Nested R x x' := by
  classical
  obtain ⟨a, b, ab⟩ := exists_pair_ne B
  simp only [trim_iff]
  constructor
  · intro h x x' hx hx' e
    by_cases k : x' = x
    · subst k; exact .inl fun _ h => h
    · exact h (fun z => if z = x then a else b) x x' hx hx' e (by simpa [k] using ab)
  · exact fun h q x x' hx hx' e _ => h x x' hx hx' e

/-- MAIN 3. Trimming by marks only, one question: the obstruction is a pair of marks, each giving one answer. -/
theorem marks_iff (s : X → V) (R : X → Y → Prop) (q : X → B) :
    (∀ C, Carries s (trim R Set.univ C) q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → (∀ z, R z y → q z = q x) → (∀ z, R z y' → q z = q x') →
        q x = q x' := by
  constructor
  · intro h x x' y y' h1 h2 e p p'
    refine h {y, y'} ?_ x x' ⟨y, h1, trivial, .inl rfl⟩ ⟨y', h2, trivial, .inr rfl⟩ e
    rintro u u' m ⟨a, -, hm⟩ ⟨b, -, -⟩
    rcases hm with rfl | rfl
    exacts [(p u a).trans (p u' b).symm, (p' u a).trans (p' u' b).symm]
  · rintro h C m x x' ⟨y, h1, -, h3⟩ ⟨y', h1', -, h3'⟩ e
    exact h x x' y y' h1 h1' e (fun z hz => m z x y ⟨hz, trivial, h3⟩ ⟨h1, trivial, h3⟩)
      (fun z hz => m z x' y' ⟨hz, trivial, h3'⟩ ⟨h1', trivial, h3'⟩)

/-- all questions, marks only: any two marks of different cases with one summary have a case in common -/
theorem marks_all_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ q : X → B, ∀ C, Carries s (trim R Set.univ C) q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → ∃ z, R z y ∧ R z y' := by
  classical
  obtain ⟨a, b, ab⟩ := exists_pair_ne B
  simp only [marks_iff]
  constructor
  · intro h x x' y y' h1 h2 e
    by_contra n; push Not at n
    have := h (fun z => if R z y then a else b) x x' y y' h1 h2 e (fun z hz => by simp [hz, h1])
      (fun z hz => by simp [show ¬ R z y from fun k => n z k hz, show ¬ R x' y from fun k => n x' k h2])
    simp [h1, show ¬ R x' y from fun k => n x' k h2] at this
    exact ab this
  · intro h q x x' y y' h1 h2 e p p'
    obtain ⟨z, a, b⟩ := h x x' y y' h1 h2 e
    exact (p z a).symm.trans (p' z b)

/-! ### Deleting -/
/-- MAIN 4. One question, all deletions: cases with one summary and different answers must have one and the same single mark. -/
theorem delete_iff (s : X → V) (R : X → Y → Prop) (q : X → B) :
    (∀ R' : X → Y → Prop, (∀ x y, R' x y → R x y) → Carries s R' q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → q x ≠ q x' → y = y' := by
  constructor
  · intro h x x' y y' h1 h2 e ne
    by_contra n
    refine ne (h (fun u m => (u = x ∧ m = y) ∨ (u = x' ∧ m = y')) ?_ ?_ x x' ⟨y, .inl ⟨rfl, rfl⟩⟩ ⟨y', .inr ⟨rfl, rfl⟩⟩ e)
    · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · rintro u u' m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, c⟩ | ⟨rfl, c⟩)
      exacts [rfl, absurd c n, absurd c.symm n, rfl]
  · rintro h R' sub m x x' ⟨y, h1⟩ ⟨y', h2⟩ e
    by_contra ne
    obtain rfl := h x x' y y' (sub _ _ h1) (sub _ _ h2) e ne
    exact ne (m x x' y h1 h2)

theorem delete_all_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ q : X → B, ∀ R' : X → Y → Prop, (∀ x y, R' x y → R x y) → Carries s R' q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → x ≠ x' → y = y' := by
  classical
  obtain ⟨a, b, ab⟩ := exists_pair_ne B
  simp only [delete_iff]
  constructor
  · exact fun h x x' y y' h1 h2 e ne => h (fun z => if z = x then a else b) x x' y y' h1 h2 e
      (by simpa [Ne.symm ne] using ab)
  · exact fun h q x x' y y' h1 h2 e ne => h x x' y y' h1 h2 e fun k => ne (k ▸ rfl)

/-! ### Adding, within a set `P` of permitted pairs (`P` everything, or `s x = t y`) -/
/-- MAIN 5. One question, all permitted additions. -/
theorem add_iff (s : X → V) {P R : X → Y → Prop} (hR : ∀ x y, R x y → P x y) (q : X → B) :
    (∀ R' : X → Y → Prop, (∀ x y, R x y → R' x y) → (∀ x y, R' x y → P x y) → Carries s R' q) ↔
      (MarksSettle R q → ∀ x x' y y', y ≠ y' → P x y → P x' y' → s x = s x' →
        (∀ z, R z y → q z = q x) → (∀ z, R z y' → q z = q x') → q x = q x') := by
  constructor
  · intro h m x x' y y' n p p' e k k'
    refine h (fun u v => R u v ∨ (u = x ∧ v = y) ∨ (u = x' ∧ v = y')) (fun _ _ => .inl) ?_ ?_ x x'
      ⟨y, .inr (.inl ⟨rfl, rfl⟩)⟩ ⟨y', .inr (.inr ⟨rfl, rfl⟩)⟩ e
    · rintro _ _ (r | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hR _ _ r, p, p']
    · rintro u u' v (r | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (r' | ⟨rfl, c⟩ | ⟨rfl, c⟩)
      · exact m _ _ _ r r'
      · subst c; exact k _ r
      · subst c; exact k' _ r
      · exact (k _ r').symm
      · rfl
      · exact absurd c n
      · exact (k' _ r').symm
      · exact absurd c.symm n
      · rfl
  · rintro h R' sub hP m x x' ⟨y, h1⟩ ⟨y', h2⟩ e
    by_contra ne
    refine ne (h (fun u u' v a b => m u u' v (sub _ _ a) (sub _ _ b)) x x' y y' ?_ (hP _ _ h1) (hP _ _ h2) e
      (fun z hz => m z x y (sub _ _ hz) h1) fun z hz => m z x' y' (sub _ _ hz) h2)
    rintro rfl; exact ne (m x x' y h1 h2)

/-- the case of matched additions -/
theorem add_matched_iff {s : X → V} {t : Y → V} {R : X → Y → Prop} (hR : Matched s t R) (q : X → B) :
    (∀ R' : X → Y → Prop, (∀ x y, R x y → R' x y) → Matched s t R' → Carries s R' q) ↔
      (MarksSettle R q → ∀ x x' y y', y ≠ y' → s x = t y → s x' = t y' → s x = s x' →
        (∀ z, R z y → q z = q x) → (∀ z, R z y' → q z = q x') → q x = q x') := add_iff s hR q

theorem Linked.mono {R R' : X → Y → Prop} (h : ∀ x y, R x y → R' x y) {x x' : X} (l : Linked R x x') : Linked R' x x' :=
  EqvGen.mono (fun _ _ ⟨y, a, b⟩ => ⟨y, h _ _ a, h _ _ b⟩) _ _ l

/-- All questions, all permitted additions: it is enough to add two pairs. -/
theorem add_all_iff [Nontrivial B] (s : X → V) {P R : X → Y → Prop} (hR : ∀ x y, R x y → P x y) :
    (∀ q : X → B, ∀ R' : X → Y → Prop, (∀ x y, R x y → R' x y) → (∀ x y, R' x y → P x y) → Carries s R' q) ↔
      ∀ x x' y y', P x y → P x' y' → s x = s x' →
        Linked (fun u v => R u v ∨ (u = x ∧ v = y) ∨ (u = x' ∧ v = y')) x x' := by
  constructor
  · intro h x x' y y' p p' e
    refine (all_carry_iff (B := B) s _).1 (fun q => h q _ (fun _ _ => .inl) ?_) x x'
      ⟨y, .inr (.inl ⟨rfl, rfl⟩)⟩ ⟨y', .inr (.inr ⟨rfl, rfl⟩)⟩ e
    rintro _ _ (r | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hR _ _ r, p, p']
  · intro h q R' sub hP
    refine (all_carry_iff s R').2 (fun x x' ⟨y, h1⟩ ⟨y', h2⟩ e => (h x x' y y' (hP _ _ h1) (hP _ _ h2) e).mono ?_) q
    rintro _ _ (r | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [sub _ _ r, h1, h2]

/-- MAIN 6. If every case already occurs, additions never destroy carrying over. -/
theorem add_safe {s : X → V} {R R' : X → Y → Prop} {q : X → B} (all : ∀ x, Occurs R x)
    (sub : ∀ x y, R x y → R' x y) (h : Carries s R q) : Carries s R' q :=
  fun m x x' _ _ e => h (fun u u' v a b => m u u' v (sub _ _ a) (sub _ _ b)) x x' (all x) (all x') e

/-- Deleting and then adding reaches every relation, so what survives both survives in every relation. -/
theorem every_relation_iff (s : X → V) (P : X → Y → Prop) (q : X → B) :
    (∀ R' : X → Y → Prop, (∀ x y, R' x y → P x y) → Carries s R' q) ↔
      ∀ x x' y y', y ≠ y' → P x y → P x' y' → s x = s x' → q x = q x' := by
  have := add_iff s (P := P) (R := fun _ _ => False) (fun _ _ h => h.elim) q
  simp only [false_imp_iff, implies_true, true_imp_iff] at this
  rw [this]
  exact ⟨fun h => h (fun _ _ _ a => a.elim), fun h _ => h⟩

theorem every_relation_all_iff [Nontrivial B] (s : X → V) :
    (∀ (q : X → B) (R' : X → Y → Prop), Carries s R' q) ↔ Function.Injective s ∨ Subsingleton Y := by
  classical
  obtain ⟨a, b, ab⟩ := exists_pair_ne B
  have key := fun q : X → B => every_relation_iff s (fun (_ : X) (_ : Y) => True) q
  simp only [implies_true, true_imp_iff] at key
  simp only [key]
  constructor
  · intro h
    by_contra c; push Not at c
    obtain ⟨c1, c2⟩ := c
    unfold Function.Injective at c1; push Not at c1
    obtain ⟨x, x', e, ne⟩ := c1
    obtain ⟨y, y', n⟩ := exists_pair_ne Y
    have := h (fun z => if z = x then a else b) x x' y y' n e
    simp [Ne.symm ne] at this; exact ab this
  · rintro (h | h) q x x' y y' n e
    exacts [congrArg q (h e), absurd (Subsingleton.elim _ _) n]

/-! ### Strictness, with one summary for all cases and `B = Bool` -/
def one (X : Type) : X → Unit := fun _ => ()
/-- two cases with marks {0,2}, {1,2}: all is well now, not after trimming by marks -/
theorem now_not_marks : let R : Fin 2 → Fin 3 → Prop := fun x y => y.val = x.val ∨ y = 2
    (∀ q : Fin 2 → Bool, Carries (one _) R q) ∧ ¬ ∀ q : Fin 2 → Bool, ∀ C, Carries (one _) (trim R Set.univ C) q := by
  intro R
  rw [all_carry_iff, marks_all_iff]
  refine ⟨fun x x' _ _ _ => .rel _ _ ⟨2, .inr rfl, .inr rfl⟩, fun h => ?_⟩
  obtain ⟨z, h1, h2⟩ := h 0 1 0 1 (.inl rfl) (.inl rfl) rfl
  revert h1 h2; revert z; simp only [R]; decide
/-- three cases with marks {0}, {1}, {0,1}: safe for trimming by marks, not for trimming cases -/
theorem marks_not_trim : let R : Fin 3 → Fin 2 → Prop := fun x y => y.val = x.val ∨ x = 2
    (∀ q : Fin 3 → Bool, ∀ C, Carries (one _) (trim R Set.univ C) q) ∧ ¬ ∀ q : Fin 3 → Bool, ∀ A C, Carries (one _) (trim R A C) q := by
  intro R
  rw [marks_all_iff, trim_all_iff]
  refine ⟨fun _ _ y y' _ _ _ => ⟨2, .inr rfl, .inr rfl⟩, fun h => ?_⟩
  have := h 0 1 ⟨0, .inl rfl⟩ ⟨1, .inl rfl⟩ rfl
  revert this; simp only [R, Nested]; decide
/-- two cases with marks {0}, {0,1}: safe for trimming, not for deleting -/
theorem trim_not_delete : let R : Fin 2 → Fin 2 → Prop := fun x y => y.val ≤ x.val
    (∀ q : Fin 2 → Bool, ∀ A C, Carries (one _) (trim R A C) q) ∧
      ¬ ∀ q : Fin 2 → Bool, ∀ R' : Fin 2 → Fin 2 → Prop, (∀ x y, R' x y → R x y) → Carries (one _) R' q := by
  intro R
  rw [trim_all_iff, delete_all_iff]
  refine ⟨fun x x' _ _ _ => ?_, fun h => ?_⟩
  · rcases le_total x x' with h | h
    exacts [.inl fun y (k : y.val ≤ x.val) => k.trans h, .inr fun y (k : y.val ≤ x'.val) => k.trans h]
  · exact absurd (h 0 1 0 1 (by simp [R]) (by simp [R]) rfl (by decide)) (by decide)
/-- one occurring case, one not: safe for every deletion, not for additions -/
theorem delete_not_add : let R : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 0
    (∀ q : Fin 2 → Bool, ∀ R' : Fin 2 → Fin 2 → Prop, (∀ x y, R' x y → R x y) → Carries (one _) R' q) ∧
      ¬ ∀ q : Fin 2 → Bool, ∀ R' : Fin 2 → Fin 2 → Prop, (∀ x y, R x y → R' x y) → Carries (one _) R' q := by
  intro R
  rw [delete_all_iff]
  refine ⟨fun x x' y y' h h' _ ne => absurd (h.1.trans h'.1.symm) ne, fun h => ?_⟩
  have := h (fun x => x = 0) (fun x y => x = y) (by rintro x y ⟨rfl, rfl⟩; rfl)
    (by rintro x x' y rfl rfl; rfl) 0 1 ⟨0, rfl⟩ ⟨1, rfl⟩ rfl
  simp at this
/-- Additions can also repair: once every case has every mark, all questions carry over. -/
theorem full_carries (s : X → V) (q : X → B) : Carries s (fun (_ : X) (_ : Y) => True) q :=
  fun m x x' ⟨y, _⟩ _ _ => m x x' y trivial trivial
end F2
open F2
#print axioms all_carry_iff
#print axioms all_carry_matched
#print axioms trim_iff
#print axioms trim_all_iff
#print axioms marks_iff
#print axioms marks_all_iff
#print axioms delete_iff
#print axioms delete_all_iff
#print axioms add_iff
#print axioms add_matched_iff
#print axioms add_all_iff
#print axioms add_safe
#print axioms every_relation_iff
#print axioms every_relation_all_iff
#print axioms now_not_marks
#print axioms marks_not_trim
#print axioms trim_not_delete
#print axioms delete_not_add
