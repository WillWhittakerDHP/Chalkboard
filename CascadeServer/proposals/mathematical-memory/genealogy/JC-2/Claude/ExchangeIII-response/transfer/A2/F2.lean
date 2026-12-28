import Mathlib
open Set
namespace F2
variable {X Y V B : Type*}

def Occ (R : X → Y → Prop) (x : X) : Prop := ∃ y, R x y
def OccM (R : X → Y → Prop) (y : Y) : Prop := ∃ x, R x y
def Matched (R : X → Y → Prop) (s : X → V) (t : Y → V) : Prop := ∀ x y, R x y → s x = t y
def MarksSettle (R : X → Y → Prop) (q : X → B) : Prop := ∀ x x' y, R x y → R x' y → q x = q x'
def SumSettles (R : X → Y → Prop) (s : X → V) (q : X → B) : Prop :=
  ∀ x x', Occ R x → Occ R x' → s x = s x' → q x = q x'
def Carries (R : X → Y → Prop) (s : X → V) (q : X → B) : Prop := MarksSettle R q → SumSettles R s q
def trim (R : X → Y → Prop) (A : Set X) (C : Set Y) : X → Y → Prop := fun x y => R x y ∧ x ∈ A ∧ y ∈ C
def Share (R : X → Y → Prop) (x x' : X) : Prop := ∃ y, R x y ∧ R x' y
/-- joined by a finite chain of cases, neighbours sharing a mark -/
def Joined (R : X → Y → Prop) : X → X → Prop := Relation.EqvGen (Share R)
def AllCarry (B : Type*) (R : X → Y → Prop) (s : X → V) : Prop := ∀ q : X → B, Carries R s q

theorem Joined.eq {R : X → Y → Prop} {q : X → B} (hq : MarksSettle R q) {x x' : X}
    (h : Joined R x x') : q x = q x' := by
  induction h with
  | rel a b h => obtain ⟨y, h1, h2⟩ := h; exact hq a b y h1 h2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem Joined.mono {R R' : X → Y → Prop} (h : ∀ x y, R x y → R' x y) {x x' : X}
    (hj : Joined R x x') : Joined R' x x' :=
  hj.rec (motive := fun a b _ => Joined R' a b)
    (fun _ _ ⟨y, a, b⟩ => .rel _ _ ⟨y, h _ _ a, h _ _ b⟩) (fun _ => .refl _)
    (fun _ _ _ i => i.symm) (fun _ _ _ _ _ i j => i.trans _ _ _ j)

/-- turn a proposition settled by the marks into a two-valued question -/
theorem AllCarry.prop [Nontrivial B] {R : X → Y → Prop} {s : X → V} (h : AllCarry B R s)
    (p : X → Prop) (hp : ∀ x x', Share R x x' → p x → p x')
    {x x' : X} (hx : Occ R x) (hx' : Occ R x') (e : s x = s x') : p x → p x' := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne B
  have := h (fun z => if p z then a else b) (by
    intro z z' y h1 h2
    have i : p z ↔ p z' := ⟨hp z z' ⟨y, h1, h2⟩, hp z' z ⟨y, h2, h1⟩⟩
    simp [i]) x x' hx hx' e
  intro px
  by_contra px'
  simp [px, px', hab] at this

theorem allCarry_iff [Nontrivial B] (R : X → Y → Prop) (s : X → V) :
    AllCarry B R s ↔ ∀ x x', Occ R x → Occ R x' → s x = s x' → Joined R x x' := by
  constructor
  · intro h x x' hx hx' e
    exact h.prop (Joined R x) (fun z z' hz j => j.trans _ _ _ (.rel _ _ hz)) hx hx' e (.refl _)
  · intro h q hq x x' hx hx' e
    exact (h x x' hx hx' e).eq hq

theorem matched_marks_of_sum {R : X → Y → Prop} {s : X → V} {t : Y → V} (hm : Matched R s t)
    {q : X → B} (h : SumSettles R s q) : MarksSettle R q :=
  fun x x' y h1 h2 => h x x' ⟨y, h1⟩ ⟨y, h2⟩ ((hm _ _ h1).trans (hm _ _ h2).symm)

theorem trim_trim (R : X → Y → Prop) (A A' : Set X) (C C' : Set Y) :
    trim (trim R A C) A' C' = trim R (A ∩ A') (C ∩ C') := by
  funext x y; simp only [trim, mem_inter_iff, eq_iff_iff]; tauto

/-! trimming both sides -/
theorem trim_one_iff (R : X → Y → Prop) (s : X → V) (q : X → B) :
    (∀ A C, Carries (trim R A C) s q) ↔
      ∀ x x', s x = s x' → q x ≠ q x' → (∀ y, R x y → R x' y) ∨ (∀ y, R x' y → R x y) := by
  constructor
  · intro h x x' e hq
    by_contra hc
    push Not at hc
    obtain ⟨⟨y, h1, h2⟩, y', h3, h4⟩ := hc
    refine hq (h {x, x'} {y, y'} ?_ x x' ⟨y, h1, by simp, by simp⟩ ⟨y', h3, by simp, by simp⟩ e)
    rintro a b m ⟨ha, rfl | rfl, rfl | rfl⟩ ⟨hb, rfl | rfl, _⟩ <;> first | rfl | contradiction
  · intro h A C hm x x' ⟨y, h1, hA, hy⟩ ⟨y', h2, hA', hy'⟩ e
    by_contra hq
    rcases h x x' e hq with h' | h'
    · exact hq (hm x x' y ⟨h1, hA, hy⟩ ⟨h' y h1, hA', hy⟩)
    · exact hq (hm x x' y' ⟨h' y' h2, hA, hy'⟩ ⟨h2, hA', hy'⟩)

theorem sep [Nontrivial B] {x x' : X} (h : x ≠ x') : ∃ q : X → B, q x ≠ q x' := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne B
  exact ⟨fun z => if z = x then a else b, by simp [h.symm, hab]⟩

theorem trim_all_iff [Nontrivial B] (R : X → Y → Prop) (s : X → V) :
    (∀ A C, AllCarry B (trim R A C) s) ↔
      ∀ x x', s x = s x' → (∀ y, R x y → R x' y) ∨ (∀ y, R x' y → R x y) := by
  constructor
  · intro h x x' e
    by_cases hx : x = x'
    · subst hx; exact .inl fun _ h => h
    · obtain ⟨q, hq⟩ := sep (B := B) hx
      exact (trim_one_iff R s q).1 (fun A C => h A C q) x x' e hq
  · intro h A C q
    exact (trim_one_iff R s q).2 (fun x x' e _ => h x x' e) A C

/-! trimming by marks only -/
/-- marks all of whose cases give `q` one value -/
def Pure (R : X → Y → Prop) (q : X → B) : Set Y := {y | ∀ x x', R x y → R x' y → q x = q x'}

theorem markTrim_one_iff (R : X → Y → Prop) (s : X → V) (q : X → B) :
    (∀ C, Carries (trim R univ C) s q) ↔ SumSettles (trim R univ (Pure R q)) s q := by
  constructor
  · intro h
    exact h _ fun x x' y h1 h2 => h1.2.2 x x' h1.1 h2.1
  · rintro h C hm x x' ⟨y, h1, _, hy⟩ ⟨y', h2, _, hy'⟩ e
    have pure : ∀ y ∈ C, y ∈ Pure R q := fun y hy a b ha hb =>
      hm a b y ⟨ha, trivial, hy⟩ ⟨hb, trivial, hy⟩
    exact h x x' ⟨y, h1, trivial, pure y hy⟩ ⟨y', h2, trivial, pure y' hy'⟩ e

theorem markTrim_all_iff [Nontrivial B] (R : X → Y → Prop) (s : X → V) :
    (∀ C, AllCarry B (trim R univ C) s) ↔
      ∀ x x' y y', s x = s x' → R x y → R x' y' → ∃ z, R z y ∧ R z y' := by
  constructor
  · intro h x x' y y' e h1 h2
    by_contra hc
    push Not at hc
    refine hc x' ((h {y, y'}).prop (fun z => R z y) ?_ (x := x) (x' := x')
      ⟨y, h1, trivial, by simp⟩ ⟨y', h2, trivial, by simp⟩ e h1) h2
    rintro z z' ⟨m, ⟨a, _, rfl | rfl⟩, b, _, _⟩ hz
    · exact b
    · exact absurd a (hc z hz)
  · rintro h C q hm x x' ⟨y, h1, _, hy⟩ ⟨y', h2, _, hy'⟩ e
    obtain ⟨z, a, b⟩ := h x x' y y' e h1 h2
    exact (hm x z y ⟨h1, trivial, hy⟩ ⟨a, trivial, hy⟩).trans
      (hm z x' y' ⟨b, trivial, hy'⟩ ⟨h2, trivial, hy'⟩)

/-! deleting -/
theorem delete_one_iff (R : X → Y → Prop) (s : X → V) (q : X → B) :
    (∀ R' : X → Y → Prop, (∀ x y, R' x y → R x y) → Carries R' s q) ↔
      ∀ x x' y y', s x = s x' → q x ≠ q x' → R x y → R x' y' → y = y' := by
  constructor
  · intro h x x' y y' e hq h1 h2
    by_contra hy
    refine hq (h (fun a b => (a = x ∧ b = y) ∨ (a = x' ∧ b = y')) ?_ ?_ x x'
      ⟨y, .inl ⟨rfl, rfl⟩⟩ ⟨y', .inr ⟨rfl, rfl⟩⟩ e)
    · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · rintro a b m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
        first | rfl | exact absurd h hy | exact absurd h.symm hy
  · rintro h R' hR hm x x' ⟨y, h1⟩ ⟨y', h2⟩ e
    by_contra hq
    obtain rfl := h x x' y y' e hq (hR _ _ h1) (hR _ _ h2)
    exact hq (hm x x' y h1 h2)

theorem delete_all_iff [Nontrivial B] (R : X → Y → Prop) (s : X → V) :
    (∀ R' : X → Y → Prop, (∀ x y, R' x y → R x y) → AllCarry B R' s) ↔
      ∀ x x' y y', s x = s x' → x ≠ x' → R x y → R x' y' → y = y' := by
  constructor
  · intro h x x' y y' e hx
    obtain ⟨q, hq⟩ := sep (B := B) hx
    exact (delete_one_iff R s q).1 (fun R' hR => h R' hR q) x x' y y' e hq
  · intro h R' hR q
    exact (delete_one_iff R s q).2
      (fun x x' y y' e hq => h x x' y y' e fun e' => hq (e' ▸ rfl)) R' hR

/-! adding -/
theorem add_unsettled {R R' : X → Y → Prop} (h : ∀ x y, R x y → R' x y) (s : X → V) {q : X → B}
    (hq : ¬ MarksSettle R q) : Carries R' s q :=
  fun hm => absurd (fun x x' y a b => hm x x' y (h _ _ a) (h _ _ b)) hq

theorem add_matched_iff [Nontrivial B] {R : X → Y → Prop} {s : X → V} {t : Y → V}
    (hm : Matched R s t) :
    (∀ R' : X → Y → Prop, (∀ x y, R x y → R' x y) → Matched R' s t → AllCarry B R' s) ↔
      ∀ v, (∀ x x', s x = v → s x' = v → x = x') ∨ (∀ y y', t y = v → t y' = v → y = y') ∨
        ((∀ x x', Occ R x → Occ R x' → s x = v → s x' = v → Joined R x x') ∧
          ((∀ x, s x = v → Occ R x) ∨ (∀ y, t y = v → OccM R y))) := by
  constructor
  · intro h v
    by_contra hc
    push Not at hc
    obtain ⟨⟨x0, x1, sx0, sx1, hx⟩, ⟨y0, y1, ty0, ty1, hy⟩, hc⟩ := hc
    obtain ⟨⟨a, sa, ha⟩, b, tb, hb⟩ := hc fun x x' ox ox' e e' =>
      (allCarry_iff R s).1 (h R (fun _ _ h => h) hm) x x' ox ox' (e.trans e'.symm)
    by_cases hocc : ∃ c, s c = v ∧ Occ R c
    · obtain ⟨c, sc, oc⟩ := hocc
      have := (h (fun x y => R x y ∨ (x = a ∧ y = b)) (fun _ _ h => .inl h) (by
        rintro x y (h | ⟨rfl, rfl⟩)
        · exact hm _ _ h
        · exact sa.trans tb.symm)).prop (fun z => z = a) (by
          rintro z z' ⟨y, h1 | ⟨_, rfl⟩, h2⟩ rfl
          · exact absurd ⟨y, h1⟩ ha
          · rcases h2 with h2 | h2
            · exact absurd ⟨z', h2⟩ hb
            · exact h2.1) (x := a) (x' := c) ⟨b, .inr ⟨rfl, rfl⟩⟩
          (oc.imp fun _ h => .inl h) (sa.trans sc.symm) rfl
      exact ha (this ▸ oc)
    · push Not at hocc
      have hocm : ∀ y, t y = v → ∀ x, ¬ R x y := fun y ty x h =>
        hocc x ((hm _ _ h).trans ty) ⟨y, h⟩
      have := (h (fun x y => R x y ∨ (x = x0 ∧ y = y0) ∨ (x = x1 ∧ y = y1))
        (fun _ _ h => .inl h) (by
          rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hm _ _ h
          · exact sx0.trans ty0.symm
          · exact sx1.trans ty1.symm)).prop (fun z => z = x0) (by
            rintro z z' ⟨y, h1, h2⟩ rfl
            rcases h1 with h1 | ⟨_, rfl⟩ | ⟨e, _⟩
            · exact absurd ⟨y, h1⟩ (hocc _ sx0)
            · rcases h2 with h2 | h2 | h2
              · exact absurd h2 (hocm _ ty0 _)
              · exact h2.1
              · exact absurd h2.2 hy
            · exact absurd e hx) (x := x0) (x' := x1) ⟨y0, .inr (.inl ⟨rfl, rfl⟩)⟩
            ⟨y1, .inr (.inr ⟨rfl, rfl⟩)⟩ (sx0.trans sx1.symm) rfl
      exact hx this.symm
  · intro h R' hR hm'
    rw [allCarry_iff]
    rintro x x' ⟨y, h1⟩ ⟨y', h2⟩ e
    rcases h (s x) with h | h | ⟨hj, h | h⟩
    · rw [h x x' rfl e.symm]; exact .refl _
    · obtain rfl := h y y' (hm' _ _ h1).symm ((hm' _ _ h2).symm.trans e.symm)
      exact .rel _ _ ⟨y, h1, h2⟩
    · exact (hj x x' (h _ rfl) (h _ e.symm) rfl e.symm).mono hR
    · obtain ⟨z, hz⟩ := h y (hm' _ _ h1).symm
      obtain ⟨z', hz'⟩ := h y' ((hm' _ _ h2).symm.trans e.symm)
      have a : Joined R' x z := .rel _ _ ⟨y, h1, hR _ _ hz⟩
      have b : Joined R' z' x' := .rel _ _ ⟨y', hR _ _ hz', h2⟩
      refine (a.trans _ _ _ ((hj z z' ⟨y, hz⟩ ⟨y', hz'⟩ ?_ ?_).mono hR)).trans _ _ _ b
      · exact (hm _ _ hz).trans (hm' _ _ h1).symm
      · exact (hm _ _ hz').trans ((hm' _ _ h2).symm.trans e.symm)

/-- one question, all matched additions -/
theorem add_one_iff {R : X → Y → Prop} {s : X → V} {t : Y → V} (hm : Matched R s t) (q : X → B) :
    (∀ R' : X → Y → Prop, (∀ x y, R x y → R' x y) → Matched R' s t → Carries R' s q) ↔
      ¬ MarksSettle R q ∨ SumSettles R s q ∧
        ∀ v, (∀ x x', s x = v → s x' = v → q x = q x') ∨ (∀ y y', t y = v → t y' = v → y = y') ∨
          (∀ y, t y = v → OccM R y) := by
  constructor
  · intro h
    by_cases hs : MarksSettle R q
    swap
    · exact .inl hs
    have hS := h R (fun _ _ h => h) hm hs
    refine .inr ⟨hS, fun v => ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨x0, x1, sx0, sx1, hx⟩, ⟨y0, y1, ty0, ty1, hy⟩, b, tb, hb⟩ := hc
    by_cases hocc : ∃ c, s c = v ∧ Occ R c
    · obtain ⟨c, sc, oc⟩ := hocc
      obtain ⟨a, sa, ha⟩ : ∃ a, s a = v ∧ q a ≠ q c := by
        by_cases e : q x0 = q c
        · exact ⟨x1, sx1, fun e' => hx (e.trans e'.symm)⟩
        · exact ⟨x0, sx0, e⟩
      refine ha (h (fun x y => R x y ∨ (x = a ∧ y = b)) (fun _ _ h => .inl h) ?_ ?_ a c
        ⟨b, .inr ⟨rfl, rfl⟩⟩ (oc.imp fun _ h => .inl h) (sa.trans sc.symm))
      · rintro x y (h | ⟨rfl, rfl⟩)
        · exact hm _ _ h
        · exact sa.trans tb.symm
      · rintro z z' y (h1 | ⟨rfl, rfl⟩) (h2 | ⟨rfl, h2⟩)
        · exact hs _ _ _ h1 h2
        · exact absurd ⟨z, h2 ▸ h1⟩ hb
        · exact absurd ⟨z', h2⟩ hb
        · rfl
    · push Not at hocc
      have hocm : ∀ y, t y = v → ∀ x, ¬ R x y := fun y ty x h =>
        hocc x ((hm _ _ h).trans ty) ⟨y, h⟩
      refine hx (h (fun x y => R x y ∨ (x = x0 ∧ y = y0) ∨ (x = x1 ∧ y = y1))
        (fun _ _ h => .inl h) ?_ ?_ x0 x1 ⟨y0, .inr (.inl ⟨rfl, rfl⟩)⟩
        ⟨y1, .inr (.inr ⟨rfl, rfl⟩)⟩ (sx0.trans sx1.symm))
      · rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hm _ _ h
        · exact sx0.trans ty0.symm
        · exact sx1.trans ty1.symm
      · rintro z z' y (h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h2 | ⟨rfl, h2⟩ | ⟨rfl, h2⟩) <;>
          first
            | rfl
            | exact hs _ _ _ h1 h2
            | exact absurd h2 hy
            | exact absurd h2.symm hy
            | exact absurd h2 (hocm _ ty0 _)
            | exact absurd h2 (hocm _ ty1 _)
            | exact absurd (h2 ▸ h1) (hocm _ ty0 _)
            | exact absurd (h2 ▸ h1) (hocm _ ty1 _)
  · rintro (h | ⟨hS, h⟩) R' hR hm'
    · exact add_unsettled hR s h
    · rintro hs x x' ⟨y, h1⟩ ⟨y', h2⟩ e
      have ty := (hm' _ _ h1).symm
      have ty' := (hm' _ _ h2).symm.trans e.symm
      rcases h (s x) with h | h | h
      · exact h x x' rfl e.symm
      · obtain rfl := h y y' ty ty'
        exact hs _ _ _ h1 h2
      · obtain ⟨z, hz⟩ := h y ty
        obtain ⟨z', hz'⟩ := h y' ty'
        exact (hs _ _ _ h1 (hR _ _ hz)).trans ((hS z z' ⟨y, hz⟩ ⟨y', hz'⟩
          ((hm _ _ hz).trans (ty.trans (ty'.symm.trans (hm _ _ hz').symm)))).trans
          (hs _ _ _ (hR _ _ hz') h2))

/-! combining -/
theorem union_iff [Nontrivial B] {R₁ R₂ : X → Y → Prop} {s : X → V} {t : Y → V}
    (m₁ : Matched R₁ s t) (m₂ : Matched R₂ s t) (h₁ : AllCarry B R₁ s) (h₂ : AllCarry B R₂ s) :
    AllCarry B (fun x y => R₁ x y ∨ R₂ x y) s ↔
      ∀ x x', Occ R₁ x → Occ R₂ x' → s x = s x' →
        ∃ z z' y, s z = s x ∧ R₁ z y ∧ R₂ z' y ∨ s z = s x ∧ z = z' ∧ Occ R₁ z ∧ Occ R₂ z := by
  constructor
  · intro h x x' ⟨y, hx⟩ hx' e
    by_contra hc
    push Not at hc
    have key := h.prop (fun z => Occ R₁ z ∧ s z = s x) (by
      rintro z z' ⟨m, a, b⟩ ⟨oz, sz⟩
      have ma : s z = t m := a.elim (m₁ _ _) (m₂ _ _)
      have mb : s z' = t m := b.elim (m₁ _ _) (m₂ _ _)
      refine ⟨?_, mb.trans (ma.symm.trans sz)⟩
      rcases b with b | b
      · exact ⟨m, b⟩
      · rcases a with a | a
        · exact absurd b ((hc z z' m).1 sz a)
        · exact absurd ⟨m, a⟩ ((hc z z m).2 sz rfl oz)) (x := x) (x' := x') ⟨y, .inl hx⟩
        (hx'.imp fun _ h => .inr h) e ⟨⟨y, hx⟩, rfl⟩
    exact (hc x' x' y).2 e.symm rfl key.1 hx'
  · intro h
    rw [allCarry_iff] at h₁ h₂ ⊢
    have i₁ : ∀ {a b}, Joined R₁ a b → Joined (fun x y => R₁ x y ∨ R₂ x y) a b :=
      fun j => j.mono fun _ _ => .inl
    have i₂ : ∀ {a b}, Joined R₂ a b → Joined (fun x y => R₁ x y ∨ R₂ x y) a b :=
      fun j => j.mono fun _ _ => .inr
    have cross : ∀ x x', Occ R₁ x → Occ R₂ x' → s x = s x' →
        Joined (fun x y => R₁ x y ∨ R₂ x y) x x' := by
      intro x x' ox ox' e
      obtain ⟨z, z', y, ⟨sz, a, b⟩ | ⟨sz, rfl, a, b⟩⟩ := h x x' ox ox' e
      · have sz' : s z' = s x' := (m₂ _ _ b).trans ((m₁ _ _ a).symm.trans (sz.trans e))
        have j : Joined (fun x y => R₁ x y ∨ R₂ x y) z z' := .rel _ _ ⟨y, .inl a, .inr b⟩
        exact ((i₁ (h₁ x z ox ⟨y, a⟩ sz.symm)).trans _ _ _ j).trans _ _ _
          (i₂ (h₂ z' x' ⟨y, b⟩ ox' sz'))
      · exact (i₁ (h₁ x z ox a sz.symm)).trans _ _ _ (i₂ (h₂ z x' b ox' (sz.trans e)))
    rintro x x' ⟨y, a | a⟩ ⟨y', b | b⟩ e
    · exact i₁ (h₁ x x' ⟨y, a⟩ ⟨y', b⟩ e)
    · exact cross x x' ⟨y, a⟩ ⟨y', b⟩ e
    · exact (cross x' x ⟨y', b⟩ ⟨y, a⟩ e.symm).symm
    · exact i₂ (h₂ x x' ⟨y, a⟩ ⟨y', b⟩ e)

/-! examples: two cases with three marks; three cases with two marks -/
def P : Bool → Fin 3 → Prop := fun x y => y = 1 ∨ y = (if x then 2 else 0)
theorem markTrim_breaks : AllCarry Bool P (fun _ => ()) ∧
    ¬ ∀ C, AllCarry Bool (trim P univ C) (fun _ => ()) := by
  constructor
  · intro q hq x x' _ _ _
    exact hq x x' 1 (.inl rfl) (.inl rfl)
  · rw [markTrim_all_iff]
    intro h
    obtain ⟨z, a, b⟩ := h false true 0 2 rfl (by simp [P]) (by simp [P])
    cases z <;> simp [P] at a b
def Q : Fin 3 → Bool → Prop := fun x y => x = 1 ∨ x = (if y then 2 else 0)
theorem caseTrim_breaks : (∀ C, AllCarry Bool (trim Q univ C) (fun _ => ())) ∧
    ¬ ∀ A C, AllCarry Bool (trim Q A C) (fun _ => ()) := by
  rw [markTrim_all_iff, trim_all_iff]
  constructor
  · intro x x' y y' _ _ _
    exact ⟨1, .inl rfl, .inl rfl⟩
  · intro h
    rcases h 0 2 rfl with h | h
    · have := h false (by simp [Q]); simp [Q] at this
    · have := h true (by simp [Q]); simp [Q] at this

#print axioms allCarry_iff
#print axioms matched_marks_of_sum
#print axioms trim_trim
#print axioms trim_one_iff
#print axioms trim_all_iff
#print axioms markTrim_one_iff
#print axioms markTrim_all_iff
#print axioms delete_one_iff
#print axioms delete_all_iff
#print axioms add_unsettled
#print axioms add_matched_iff
#print axioms add_one_iff
#print axioms union_iff
#print axioms markTrim_breaks
#print axioms caseTrim_breaks
end F2
