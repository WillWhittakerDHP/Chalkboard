import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
namespace F2
variable {X Y V B : Type*}

def Occ (R : X → Y → Prop) (x : X) : Prop := ∃ y, R x y
def OccM (R : X → Y → Prop) (y : Y) : Prop := ∃ x, R x y
def MSettle (R : X → Y → Prop) (q : X → B) : Prop := ∀ x x' y, R x y → R x' y → q x = q x'
def SSettle (s : X → V) (R : X → Y → Prop) (q : X → B) : Prop :=
  ∀ x x', Occ R x → Occ R x' → s x = s x' → q x = q x'
def Carry (s : X → V) (R : X → Y → Prop) (q : X → B) : Prop := MSettle R q → SSettle s R q
def Trim (R : X → Y → Prop) (A : Set X) (C : Set Y) : X → Y → Prop :=
  fun x y => R x y ∧ x ∈ A ∧ y ∈ C
def Linked (R : X → Y → Prop) : X → X → Prop :=
  Relation.ReflTransGen fun x x' => ∃ y, R x y ∧ R x' y
def Matched (s : X → V) (t : Y → V) (R : X → Y → Prop) : Prop := ∀ x y, R x y → s x = t y
/-- the mark `y` occurs with cases of different `q`-value -/
def Mixed (R : X → Y → Prop) (q : X → B) (y : Y) : Prop := ∃ u v, R u y ∧ R v y ∧ q u ≠ q v

theorem MSettle.linked {R : X → Y → Prop} {q : X → B} (h : MSettle R q) {x x' : X}
    (l : Linked R x x') : q x = q x' := by
  induction l with
  | refl => rfl
  | tail _ e ih => obtain ⟨y, a, b⟩ := e; exact ih.trans (h _ _ y a b)

open Classical in
theorem carry_all_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ q : X → B, Carry s R q) ↔ ∀ x x', Occ R x → Occ R x' → s x = s x' → Linked R x x' := by
  constructor
  · intro h x x' hx hx' e
    obtain ⟨b, b', hb⟩ := exists_pair_ne B
    by_contra hn
    have := h (fun z => if Linked R x z then b else b') (by
      intro u v y hu hv
      have : Linked R x u ↔ Linked R x v :=
        ⟨fun l => l.tail ⟨y, hu, hv⟩, fun l => l.tail ⟨y, hv, hu⟩⟩
      simp only [this]) x x' hx hx' e
    have r : Linked R x x := Relation.ReflTransGen.refl
    simp only [hn, r, ite_true, ite_false] at this
    exact hb this
  · intro h q hm x x' hx hx' e
    exact hm.linked (h x x' hx hx' e)

/-- one question, all trimmings -/
theorem trim_iff (s : X → V) (R : X → Y → Prop) (q : X → B) :
    (∀ A C, Carry s (Trim R A C) q) ↔
      ∀ x x', s x = s x' → q x ≠ q x' → (∀ y, R x y → R x' y) ∨ (∀ y, R x' y → R x y) := by
  constructor
  · intro h x x' e hq
    by_contra hn
    push Not at hn
    obtain ⟨⟨y, a, b⟩, y', a', b'⟩ := hn
    refine hq (h {x, x'} {y, y'} ?_ x x' ⟨y, a, .inl rfl, .inl rfl⟩ ⟨y', a', .inr rfl, .inr rfl⟩ e)
    rintro u v z ⟨h1, h2 | h2, h3 | h3⟩ ⟨k1, k2 | k2, -⟩ <;> subst h2 <;> subst k2 <;>
      first | rfl | (cases h3; contradiction)
  · intro h A C hm x x' ⟨y, hy, hA, hC⟩ ⟨y', hy', hA', hC'⟩ e
    by_contra hq
    rcases h x x' e hq with k | k
    · exact hq (hm x x' y ⟨hy, hA, hC⟩ ⟨k y hy, hA', hC⟩)
    · exact hq (hm x x' y' ⟨k y' hy', hA, hC'⟩ ⟨hy', hA', hC'⟩)

/-- one question, all trimmings by marks only -/
theorem marks_iff (s : X → V) (R : X → Y → Prop) (q : X → B) :
    (∀ C, Carry s (Trim R Set.univ C) q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → q x ≠ q x' → Mixed R q y ∨ Mixed R q y' := by
  constructor
  · intro h x x' y y' a a' e hq
    by_contra hn
    rw [not_or] at hn
    refine hq (h {y, y'} ?_ x x' ⟨y, a, trivial, .inl rfl⟩ ⟨y', a', trivial, .inr rfl⟩ e)
    rintro u v z ⟨h1, -, h3 | h3⟩ ⟨k1, -, -⟩ <;> cases h3 <;> by_contra hc
    · exact hn.1 ⟨u, v, h1, k1, hc⟩
    · exact hn.2 ⟨u, v, h1, k1, hc⟩
  · intro h C hm x x' ⟨y, hy, _, hC⟩ ⟨y', hy', _, hC'⟩ e
    by_contra hq
    rcases h x x' y y' hy hy' e hq with ⟨u, v, a, b, c⟩ | ⟨u, v, a, b, c⟩
    · exact c (hm u v y ⟨a, trivial, hC⟩ ⟨b, trivial, hC⟩)
    · exact c (hm u v y' ⟨a, trivial, hC'⟩ ⟨b, trivial, hC'⟩)

/-- one question, all deletions -/
theorem delete_iff (s : X → V) (R : X → Y → Prop) (q : X → B) :
    (∀ R' : X → Y → Prop, (∀ x y, R' x y → R x y) → Carry s R' q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → q x ≠ q x' → y = y' := by
  constructor
  · intro h x x' y y' a a' e hq
    by_contra hy
    refine hq (h (fun u z => (u = x ∧ z = y) ∨ (u = x' ∧ z = y')) ?_ ?_ x x'
      ⟨y, .inl ⟨rfl, rfl⟩⟩ ⟨y', .inr ⟨rfl, rfl⟩⟩ e)
    · rintro u z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · rintro u v z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · rfl
      · exact absurd h hy
      · exact absurd h.symm hy
      · rfl
  · intro h R' sub hm x x' ⟨y, hy⟩ ⟨y', hy'⟩ e
    by_contra hq
    obtain rfl := h x x' y y' (sub _ _ hy) (sub _ _ hy') e hq
    exact hq (hm x x' y hy hy')

theorem exists_sep [Nontrivial B] (P : X → Prop) :
    ∃ q : X → B, ∀ u v, q u = q v ↔ (P u ↔ P v) := by
  classical
  obtain ⟨b, b', hb⟩ := exists_pair_ne B
  refine ⟨fun z => if P z then b else b', fun u v => ?_⟩
  by_cases h : P u <;> by_cases k : P v <;> simp [h, k, hb, hb.symm]

theorem trim_all_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ (q : X → B) A C, Carry s (Trim R A C) q) ↔
      ∀ x x', s x = s x' → (∀ y, R x y → R x' y) ∨ (∀ y, R x' y → R x y) := by
  constructor
  · intro h x x' e
    by_cases hx : x = x'
    · subst hx; exact .inl fun _ a => a
    · obtain ⟨q, hq⟩ := exists_sep (B := B) (fun z => z = x)
      exact (trim_iff s R q).1 (h q) x x' e (by rw [Ne, hq]; simp [Ne.symm hx])
  · intro h q
    exact (trim_iff s R q).2 fun x x' e _ => h x x' e

theorem marks_all_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ (q : X → B) C, Carry s (Trim R Set.univ C) q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → ∃ u, R u y ∧ R u y' := by
  constructor
  · intro h x x' y y' a a' e
    by_contra hn
    push Not at hn
    obtain ⟨q, hq⟩ := exists_sep (B := B) (fun z => R z y)
    rcases (marks_iff s R q).1 (h q) x x' y y' a a' e
      (by rw [Ne, hq]; exact fun k => hn x' (k.1 a) a') with ⟨u, v, c, d, k⟩ | ⟨u, v, c, d, k⟩
    · exact k ((hq u v).2 ⟨fun _ => d, fun _ => c⟩)
    · exact k ((hq u v).2 ⟨fun l => absurd c (hn u l), fun l => absurd d (hn v l)⟩)
  · intro h q
    refine (marks_iff s R q).2 fun x x' y y' a a' e hne => ?_
    obtain ⟨u, c, d⟩ := h x x' y y' a a' e
    by_cases k : q x = q u
    · exact .inr ⟨u, x', d, a', fun l => hne (k.trans l)⟩
    · exact .inl ⟨x, u, a, c, k⟩

theorem delete_all_iff [Nontrivial B] (s : X → V) (R : X → Y → Prop) :
    (∀ (q : X → B) (R' : X → Y → Prop), (∀ x y, R' x y → R x y) → Carry s R' q) ↔
      ∀ x x' y y', R x y → R x' y' → s x = s x' → x ≠ x' → y = y' := by
  constructor
  · intro h x x' y y' a a' e hx
    obtain ⟨q, hq⟩ := exists_sep (B := B) (fun z => z = x)
    exact (delete_iff s R q).1 (h q) x x' y y' a a' e (by rw [Ne, hq]; simp [Ne.symm hx])
  · intro h q
    exact (delete_iff s R q).2 fun x x' y y' a a' e hne => h x x' y y' a a' e (fun k => hne (k ▸ rfl))

/-! matched pairs -/
theorem matched_settle_iff {s : X → V} {t : Y → V} {R : X → Y → Prop} (hm : Matched s t R)
    (q : X → B) : Carry s R q ↔ (MSettle R q ↔ SSettle s R q) := by
  refine ⟨fun h => ⟨h, fun h x x' y a b => ?_⟩, fun h => h.1⟩
  exact h x x' ⟨y, a⟩ ⟨y, b⟩ ((hm x y a).trans (hm x' y b).symm)

/-- Every matched relation can be completed, without new cases or marks, so that all questions carry over. -/
theorem matched_repair {s : X → V} {t : Y → V} {R : X → Y → Prop} (hm : Matched s t R) :
    ∃ R' : X → Y → Prop, (∀ x y, R x y → R' x y) ∧ Matched s t R' ∧
      (∀ x, Occ R' x ↔ Occ R x) ∧ (∀ y, OccM R' y ↔ OccM R y) ∧
      ∀ (q : X → B) A C, Carry s (Trim R' A C) q := by
  refine ⟨fun x y => Occ R x ∧ OccM R y ∧ s x = t y, fun x y h => ⟨⟨y, h⟩, ⟨x, h⟩, hm x y h⟩,
    fun x y h => h.2.2, fun x => ⟨fun ⟨y, h⟩ => h.1, fun ⟨y, h⟩ => ⟨y, ⟨y, h⟩, ⟨x, h⟩, hm x y h⟩⟩,
    fun y => ⟨fun ⟨x, h⟩ => h.2.1, fun ⟨x, h⟩ => ⟨x, ⟨y, h⟩, ⟨x, h⟩, hm x y h⟩⟩, fun q => ?_⟩
  refine (trim_iff s _ q).2 fun x x' e _ => ?_
  by_cases k : Occ R x'
  · exact .inl fun y h => ⟨k, h.2.1, e.symm.trans h.2.2⟩
  · exact .inr fun y h => absurd h.1 k

/-- Which relations stay good under every further matched addition. -/
theorem matched_add_iff [Nontrivial B] {s : X → V} {t : Y → V} {R : X → Y → Prop}
    (hm : Matched s t R) :
    (∀ R' : X → Y → Prop, (∀ x y, R x y → R' x y) → Matched s t R' → ∀ q : X → B, Carry s R' q) ↔
      (∀ q : X → B, Carry s R q) ∧
      ∀ x y x' y', ¬ Occ R x → ¬ OccM R y → s x = t y → s x' = s x → t y' = s x →
        x' ≠ x → y' ≠ y → ¬ R x' y' ∧ (Occ R x' ∨ OccM R y') := by
  constructor
  · intro h
    refine ⟨h R (fun _ _ a => a) hm, fun x y x' y' hx hy e e1 e2 n1 n2 => ?_⟩
    by_contra hc
    have hc : R x' y' ∨ (¬ Occ R x' ∧ ¬ OccM R y') := by tauto
    obtain ⟨q, hq⟩ := exists_sep (B := B) (fun z => z = x)
    have := h (fun u z => R u z ∨ (u = x ∧ z = y) ∨ (u = x' ∧ z = y')) (fun _ _ a => .inl a) (by
        rintro u z (a | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hm _ _ a
        · exact e
        · exact e1.trans e2.symm) q (by
        have key : ∀ u z, (R u z ∨ (u = x ∧ z = y) ∨ (u = x' ∧ z = y')) → (u = x ↔ z = y) := by
          rintro u z (a | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨fun k => absurd ⟨z, k ▸ a⟩ hx, fun k => absurd ⟨u, k ▸ a⟩ hy⟩
          · simp
          · simp [n1, n2]
        intro u v z a b
        exact (hq u v).2 ((key u z a).trans (key v z b).symm))
      x' x ⟨y', .inr (.inr ⟨rfl, rfl⟩)⟩ ⟨y, .inr (.inl ⟨rfl, rfl⟩)⟩ e1
    rw [hq] at this
    exact n1 (this.2 rfl)
  · rintro ⟨h0, h⟩ R' sub hm'
    rw [carry_all_iff] at h0 ⊢
    have mono : ∀ {a b}, Linked R a b → Linked R' a b := by
      intro a b l
      induction l with
      | refl => exact .refl
      | tail _ e ih => obtain ⟨y, c, d⟩ := e; exact ih.tail ⟨y, sub _ _ c, sub _ _ d⟩
    rintro x1 x2 ⟨y1, p1⟩ ⟨y2, p2⟩ e
    have toR : ∀ x y a b, R' x y → R a b → s x = s a → Linked R' x a ∧ Linked R' a x := by
      intro x y a b p r es
      by_cases ox : Occ R x
      · exact ⟨mono (h0 x a ox ⟨b, r⟩ es), mono (h0 a x ⟨b, r⟩ ox es.symm)⟩
      · by_cases oy : OccM R y
        · obtain ⟨c, hc⟩ := oy
          have ec : s c = s a := (hm c y hc).trans ((hm' x y p).symm.trans es)
          exact ⟨.head ⟨y, p, sub _ _ hc⟩ (mono (h0 c a ⟨y, hc⟩ ⟨b, r⟩ ec)),
            (mono (h0 a c ⟨b, r⟩ ⟨y, hc⟩ ec.symm)).tail ⟨y, sub _ _ hc, p⟩⟩
        · refine absurd r (h x y a b ox oy (hm' x y p) es.symm ((hm a b r).symm.trans es.symm)
            (fun k => ox ⟨b, k ▸ r⟩) (fun k => oy ⟨a, k ▸ r⟩)).1
    by_cases hv : ∃ a b, R a b ∧ s x1 = s a
    · obtain ⟨a, b, r, ea⟩ := hv
      exact (toR x1 y1 a b p1 r ea).1.trans (toR x2 y2 a b p2 r (e.symm.trans ea)).2
    · have nx : ∀ x, s x = s x1 → ¬ Occ R x := fun x ex ⟨b, r⟩ => hv ⟨x, b, r, ex.symm⟩
      have ny : ∀ y, t y = s x1 → ¬ OccM R y := fun y ey ⟨a, r⟩ =>
        hv ⟨a, y, r, ((hm a y r).trans ey).symm⟩
      have f1 := (hm' _ _ p1).symm
      have f2 := (hm' _ _ p2).symm.trans e.symm
      by_cases k1 : x2 = x1
      · subst k1; exact .refl
      · by_cases k2 : y2 = y1
        · subst k2; exact .single ⟨_, p1, p2⟩
        · rcases (h x1 y1 x2 y2 (nx _ rfl) (ny _ f1) f1.symm e.symm f2 k1 k2).2 with o | o
          · exact absurd o (nx _ e.symm)
          · exact absurd o (ny _ f2)

/-! strictness; everywhere the summary is constant -/
/-- two cases, three marks: `0` has marks 0,1 and `1` has marks 1,2 -/
theorem carries_not_marks : ∃ R : Fin 2 → Fin 3 → Prop,
    (∀ q : Fin 2 → Bool, Carry (fun _ => ()) R q) ∧
    ¬ ∀ (q : Fin 2 → Bool) C, Carry (fun _ => ()) (Trim R Set.univ C) q := by
  refine ⟨fun x y => y.val = x.val ∨ y.val = x.val + 1, ?_, ?_⟩
  · intro q hm
    have : q 0 = q 1 := hm 0 1 1 (by decide) (by decide)
    rintro x x' - - -
    fin_cases x <;> fin_cases x' <;> simp [this]
  · rw [marks_all_iff]
    intro h
    exact absurd (h 0 1 0 2 (by decide) (by decide) rfl) (by decide)

/-- three cases, two marks: `0` has mark 0, `1` has mark 1, `2` has both -/
theorem marks_not_trim : ∃ R : Fin 3 → Fin 2 → Prop,
    (∀ (q : Fin 3 → Bool) C, Carry (fun _ => ()) (Trim R Set.univ C) q) ∧
    ¬ ∀ (q : Fin 3 → Bool) A C, Carry (fun _ => ()) (Trim R A C) q := by
  refine ⟨fun x y => x.val = y.val ∨ x = 2, ?_, ?_⟩
  · rw [marks_all_iff]
    exact fun _ _ _ _ _ _ _ => ⟨2, .inr rfl, .inr rfl⟩
  · rw [trim_all_iff]
    intro h
    exact absurd (h 0 1 rfl) (by decide)

/-- two cases, two marks, all pairs -/
theorem trim_not_delete : ∃ R : Fin 2 → Fin 2 → Prop,
    (∀ (q : Fin 2 → Bool) A C, Carry (fun _ => ()) (Trim R A C) q) ∧
    ¬ ∀ (q : Fin 2 → Bool) (R' : Fin 2 → Fin 2 → Prop), (∀ x y, R' x y → R x y) →
      Carry (fun _ => ()) R' q := by
  refine ⟨fun _ _ => True, ?_, ?_⟩
  · rw [trim_all_iff]; exact fun _ _ _ => .inl fun _ a => a
  · rw [delete_all_iff]
    intro h
    exact absurd (h 0 1 0 1 trivial trivial rfl (by decide)) (by decide)
#print axioms carry_all_iff
#print axioms trim_iff
#print axioms marks_iff
#print axioms delete_iff
#print axioms trim_all_iff
#print axioms marks_all_iff
#print axioms delete_all_iff
#print axioms matched_settle_iff
#print axioms matched_repair
#print axioms matched_add_iff
#print axioms carries_not_marks
#print axioms marks_not_trim
#print axioms trim_not_delete
end F2
