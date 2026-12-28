import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.SymmDiff
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Basic
open Set
namespace F4
variable {X O S : Type*}

def edit (D B E : Set X) : Set X := (E \ D) ∪ B
def run (l : List (Set X × Set X)) (E : Set X) : Set X := l.foldl (fun E p => edit p.1 p.2 E) E
def Alike (A : Set X → O) (E E' : Set X) : Prop := ∀ l, A (run l E) = A (run l E')

theorem run_single (l : List (Set X × Set X)) : ∃ D B, ∀ E, run l E = edit D B E := by
  induction l with
  | nil => exact ⟨∅, ∅, fun E => by simp [run, edit]⟩
  | cons p l ih =>
    obtain ⟨D, B, h⟩ := ih
    refine ⟨p.1 ∪ D, (p.2 \ D) ∪ B, fun E => ?_⟩
    have : run (p :: l) E = run l (edit p.1 p.2 E) := rfl
    rw [this, h]
    ext x
    simp only [edit, mem_union, mem_sdiff]
    tauto

/-- Exact criterion, for every conclusion. -/
theorem alike_iff (A : Set X → O) (E E' : Set X) :
    Alike A E E' ↔ ∀ G G', G \ G' ⊆ E \ E' → G' \ G ⊆ E' \ E → A G = A G' := by
  constructor
  · intro h G G' h1 h2
    have := h [((G \ G' ∪ G' \ G)ᶜ, G ∩ G')]
    have e1 : run [((G \ G' ∪ G' \ G)ᶜ, G ∩ G')] E = G := by
      ext x
      have a := @h1 x; have b := @h2 x
      simp only [run, List.foldl, edit, mem_union, mem_sdiff, mem_compl_iff, mem_inter_iff] at *
      tauto
    have e2 : run [((G \ G' ∪ G' \ G)ᶜ, G ∩ G')] E' = G' := by
      ext x
      have a := @h1 x; have b := @h2 x
      simp only [run, List.foldl, edit, mem_union, mem_sdiff, mem_compl_iff, mem_inter_iff] at *
      tauto
    rwa [e1, e2] at this
  · intro h l
    obtain ⟨D, B, k⟩ := run_single l
    rw [k, k]
    apply h <;> intro x <;> simp only [edit, mem_union, mem_sdiff] <;> tauto

/-- an entry that can make a difference to `A` -/
def Matters (A : Set X → O) (x : X) : Prop := ∃ F, A (insert x F) ≠ A F

theorem Alike.not_matters {A : Set X → O} {E E' : Set X} (h : Alike A E E') {x : X}
    (hx : ¬ (x ∈ E ↔ x ∈ E')) : ¬ Matters A x := by
  rintro ⟨F, hF⟩
  apply hF
  rw [alike_iff] at h
  by_cases k : x ∈ F
  · rw [insert_eq_of_mem k]
  · by_cases m : x ∈ E
    · refine h _ _ ?_ ?_
      · rintro y ⟨rfl | a, b⟩
        · exact ⟨m, fun c => hx ⟨fun _ => c, fun _ => m⟩⟩
        · exact absurd a b
      · rintro y ⟨a, b⟩; exact absurd (.inr a) b
    · have m' : x ∈ E' := by tauto
      refine (h _ _ ?_ ?_).symm
      · rintro y ⟨a, b⟩; exact absurd (.inr a) b
      · rintro y ⟨rfl | a, b⟩
        · exact ⟨m', m⟩
        · exact absurd a b

/-- If the two sets differ in finitely many entries, only entries that matter must agree. -/
theorem alike_finite_iff (A : Set X → O) {E E' : Set X} (hf : (symmDiff E E').Finite) :
    Alike A E E' ↔ ∀ x, Matters A x → (x ∈ E ↔ x ∈ E') := by
  constructor
  · intro h x hx
    by_contra k
    exact h.not_matters k hx
  · intro h
    have add : ∀ s : Set X, s.Finite → (∀ x ∈ s, ¬ Matters A x) → ∀ G, A (s ∪ G) = A G := by
      intro s hs
      induction s, hs using Set.Finite.induction_on with
      | empty => intro _ G; simp
      | @insert a s _ _ ih =>
        intro k G
        rw [insert_union]
        have : ¬ Matters A a := k a (.inl rfl)
        simp only [Matters, not_exists, not_not] at this
        rw [this, ih fun x hx => k x (.inr hx)]
    rw [alike_iff]
    intro G G' h1 h2
    have n1 : ∀ x ∈ G \ G', ¬ Matters A x := fun x hx m =>
      (h1 hx).2 ((h x m).1 (h1 hx).1)
    have n2 : ∀ x ∈ G' \ G, ¬ Matters A x := fun x hx m =>
      (h2 hx).2 ((h x m).2 (h2 hx).1)
    have f1 : (G \ G').Finite := hf.subset (h1.trans fun x hx => .inl hx)
    have f2 : (G' \ G).Finite := hf.subset (h2.trans fun x hx => .inr hx)
    rw [← add _ f1 n1 G', ← add _ f2 n2 G, sdiff_union_self, sdiff_union_self, union_comm]

/-- Finiteness is needed: "infinitely many entries are current" ignores each single entry. -/
theorem infinite_fails : (∀ x, ¬ Matters (fun F : Set ℕ => F.Infinite) x) ∧
    ¬ Alike (fun F : Set ℕ => F.Infinite) univ ∅ := by
  constructor
  · rintro x ⟨F, h⟩
    apply h
    exact propext (not_congr (Set.finite_insert (a := x) (s := F)))
  · intro h
    have := h []
    simp only [run, List.foldl, eq_iff_iff] at this
    exact this.1 infinite_univ finite_empty

/-! ### lamps. A lamp state is the set of lamps that are on. -/
def Proper (L : Set Bool) : Prop := ∃ b, L = {b}
def display (E : Set (S × Bool)) : Set Bool := {b | ∃ s, (s, b) ∈ E}
def Opposed (E : Set (S × Bool)) : Prop := (∃ s, (s, true) ∈ E) ∧ ∃ s, (s, false) ∈ E
def Faithful (p : Set (S × Bool) → Set Bool) : Prop :=
  ∀ E b, E.Nonempty → (∀ x ∈ E, x.2 = b) → p E = {b}
open Classical in
noncomputable def rule (d c : Bool) (E : Set (S × Bool)) : Set Bool :=
  if E = ∅ then {d} else if Opposed E then {c} else display E

theorem display_faithful : Faithful (display (S := S)) := by
  rintro E b ⟨⟨s, b'⟩, hx⟩ h
  ext a
  constructor
  · rintro ⟨s', hs⟩; exact h _ hs
  · rintro rfl; exact ⟨s, by rw [← h _ hx]; exact hx⟩

theorem opposed_or (E : Set (S × Bool)) : E = ∅ ∨ Opposed E ∨ ∃ b, E.Nonempty ∧ ∀ x ∈ E, x.2 = b := by
  by_cases h : E = ∅
  · exact .inl h
  · have hn := nonempty_iff_ne_empty.2 h
    by_cases a : ∃ s, (s, true) ∈ E
    · by_cases b : ∃ s, (s, false) ∈ E
      · exact .inr (.inl ⟨a, b⟩)
      · refine .inr (.inr ⟨true, hn, ?_⟩)
        rintro ⟨s, _ | _⟩ hx
        · exact absurd ⟨s, hx⟩ b
        · rfl
    · refine .inr (.inr ⟨false, hn, ?_⟩)
      rintro ⟨s, _ | _⟩ hx
      · rfl
      · exact absurd ⟨s, hx⟩ a

theorem not_opposed {E : Set (S × Bool)} {b : Bool} (h : ∀ x ∈ E, x.2 = b) : ¬ Opposed E := by
  rintro ⟨⟨s, a⟩, s', a'⟩
  exact absurd ((h _ a).trans (h _ a').symm) (by simp)

/-- `rule d c` is the one faithful map with the two given extra values. -/
theorem rule_spec (d c : Bool) (p : Set (S × Bool) → Set Bool) :
    (Faithful p ∧ p ∅ = {d} ∧ ∀ E, Opposed E → p E = {c}) ↔ p = rule d c := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext E
    rcases opposed_or E with rfl | h | ⟨b, hn, h⟩
    · simp [rule, h2]
    · have : E ≠ ∅ := by rintro rfl; exact h.1.elim fun _ a => a
      simp [rule, this, h, h3 E h]
    · simp [rule, hn.ne_empty, not_opposed h, h1 E b hn h, display_faithful E b hn h]
  · rintro rfl
    refine ⟨fun E b hn h => ?_, by simp [rule], fun E h => ?_⟩
    · simp [rule, hn.ne_empty, not_opposed h, display_faithful E b hn h]
    · have : E ≠ ∅ := by rintro rfl; exact h.1.elim fun _ a => a
      simp [rule, this, h]

theorem display_proper_iff (E : Set (S × Bool)) : Proper (display E) ↔ E ≠ ∅ ∧ ¬ Opposed E := by
  constructor
  · rintro ⟨b, hb⟩
    constructor
    · rintro rfl
      have : b ∈ display (∅ : Set (S × Bool)) := by rw [hb]; rfl
      exact this.elim fun _ a => a
    · rintro ⟨h1, h2⟩
      have a : true ∈ display E := h1
      have b' : false ∈ display E := h2
      rw [hb] at a b'
      exact absurd (Eq.trans a (Eq.symm b')) (by simp)
  · rintro ⟨h1, h2⟩
    rcases opposed_or E with h | h | ⟨b, hn, h⟩
    · exact absurd h h1
    · exact absurd h h2
    · exact ⟨b, display_faithful E b hn h⟩

/-- The display is proper exactly when all the rules give the same state. -/
theorem display_proper_iff_rules_agree (E : Set (S × Bool)) :
    Proper (display E) ↔ ∀ d c d' c', rule d c E = rule d' c' E := by
  rw [display_proper_iff]
  constructor
  · rintro ⟨h1, h2⟩ d c d' c'; simp [rule, h1, h2]
  · intro h
    constructor
    · rintro rfl
      have := h true true false true
      simp [rule] at this
    · intro o
      have ne : E ≠ ∅ := by rintro rfl; exact o.1.elim fun _ a => a
      have := h true true true false
      simp [rule, ne, o] at this

theorem ext_of_matters {A : Set X → O} (hA : ∀ x, Matters A x) (E E' : Set X) :
    Alike A E E' ↔ E = E' := by
  constructor
  · intro h
    ext x
    by_contra k
    exact h.not_matters k (hA x)
  · rintro rfl l; rfl

/-- Looking only at whether the display is proper, one must remember everything. -/
theorem display_alike_iff (E E' : Set (S × Bool)) :
    Alike (fun E => Proper (display E)) E E' ↔ E = E' := by
  apply ext_of_matters
  intro x
  refine ⟨∅, fun h => ?_⟩
  have h : Proper (display (insert x ∅)) = Proper (display (∅ : Set (S × Bool))) := h
  have h2 : Proper (display (insert x ∅)) :=
    ⟨x.2, display_faithful _ _ ⟨x, .inl rfl⟩ (by rintro y (rfl | a); rfl; exact a.elim)⟩
  rw [h, display_proper_iff] at h2
  exact h2.1 rfl

/-- A faithful map can only ignore entries for a value that it shows on the empty set. -/
theorem faithful_matters {p : Set (S × Bool) → Set Bool} (hp : Faithful p) (s : S) {b : Bool}
    (h : p ∅ ≠ {b}) : Matters p (s, b) :=
  ⟨∅, by
    rw [hp _ b ⟨(s, b), Or.inl rfl⟩ (by rintro y (rfl | a); rfl; exact a.elim)]; exact h.symm⟩

theorem faithful_alike_iff {p : Set (S × Bool) → Set Bool} (hp : Faithful p) (h : ¬ Proper (p ∅))
    (E E' : Set (S × Bool)) : Alike p E E' ↔ E = E' :=
  ext_of_matters (fun ⟨s, b⟩ => faithful_matters hp s fun k => h ⟨b, k⟩) E E'

theorem rule_ne (d : Bool) (E : Set (S × Bool)) [Decidable (∃ s, (s, !d) ∈ E)] :
    rule d (!d) E = if ∃ s, (s, !d) ∈ E then {!d} else {d} := by
  have sp := (rule_spec d (!d) (rule (S := S) d (!d))).2 rfl
  rcases opposed_or E with rfl | h | ⟨b, hn, h⟩
  · simp [rule]
  · have : ∃ s, (s, !d) ∈ E := by cases d; exacts [h.1, h.2]
    simp [sp.2.2 E h, this]
  · rw [sp.1 E b hn h]
    obtain ⟨⟨s, b'⟩, hx⟩ := hn
    by_cases k : ∃ s, (s, !d) ∈ E
    · obtain ⟨s', hs⟩ := k
      have : (!d) = b := h _ hs
      rw [ite_eq_left ⟨s', hs⟩, this]
    · have e : b' = b := h _ hx
      have : b = d := by
        by_contra c
        apply k
        refine ⟨s, ?_⟩
        have : (!d) = b' := by rw [e]; cases b <;> cases d <;> simp_all
        rw [this]; exact hx
      rw [ite_eq_right k, this]

/-- If the opposed value is the default, everything must be remembered. -/
theorem rule_alike_same_iff (d : Bool) (E E' : Set (S × Bool)) :
    Alike (rule d d) E E' ↔ E = E' := by
  have sp := (rule_spec d d (rule (S := S) d d)).2 rfl
  apply ext_of_matters
  rintro ⟨s, b⟩
  by_cases h : b = d
  · subst h
    refine ⟨{(s, !b)}, ?_⟩
    rw [sp.2.2, sp.1 _ (!b) ⟨_, rfl⟩ (by rintro _ rfl; rfl)]
    · simp
    · cases b
      · exact ⟨⟨s, .inr rfl⟩, ⟨s, .inl rfl⟩⟩
      · exact ⟨⟨s, .inl rfl⟩, ⟨s, .inr rfl⟩⟩
  · exact faithful_matters sp.1 s (by rw [sp.2.1]; simpa using Ne.symm h)

/-- If it is the other value, only the entries against the default count. -/
theorem rule_alike_diff_iff (d : Bool) (E E' : Set (S × Bool)) :
    Alike (rule d (!d)) E E' ↔ ∀ s, (s, !d) ∈ E ↔ (s, !d) ∈ E' := by
  classical
  have sp := (rule_spec d (!d) (rule (S := S) d (!d))).2 rfl
  constructor
  · intro h s
    by_contra k
    exact h.not_matters k (faithful_matters sp.1 s (by rw [sp.2.1]; simp))
  · intro h l
    obtain ⟨D, B, k⟩ := run_single l
    have : (∃ s, (s, !d) ∈ run l E) ↔ ∃ s, (s, !d) ∈ run l E' := by
      rw [k, k]; simp only [edit, mem_union, mem_sdiff, h]
    simp only [rule_ne, this]

/-! ### Direct -/
def accept (b : Bool) (_ : Set Bool) : Set Bool := {b}
open Classical in
noncomputable def takeBack (d b : Bool) (L : Set Bool) : Set Bool :=
  if L \ {b} = ∅ then {d} else L \ {b}

theorem takeBack_eq (d b a : Bool) : takeBack d b {a} = if a = b then {d} else {a} := by
  by_cases h : a = b
  · simp [takeBack, h]
  · have : ({a} : Set Bool) \ {b} = {a} := by ext x; simp; rintro rfl; exact h
    simp [takeBack, this, h]

inductive Step (S : Type*) | accept (s : S) (b : Bool) | back (b : Bool)
noncomputable def lampStep (d : Bool) (L : Set Bool) : Step S → Set Bool
  | .accept _ b => accept b L
  | .back b => takeBack d b L
/-- accepting `b` removes all entries of the other value; taking back `b` removes all entries for `b` -/
def sweep (E : Set (S × Bool)) : Step S → Set (S × Bool)
  | .accept s b => edit {x | x.2 = !b} {(s, b)} E
  | .back b => edit {x | x.2 = b} ∅ E

/-- With sweeping edits Direct follows every rule with the same default. -/
theorem direct_follows (d c : Bool) (l : List (Step S)) :
    l.foldl (lampStep d) {d} = rule d c (l.foldl sweep ∅) := by
  have sp := (rule_spec d c (rule (S := S) d c)).2 rfl
  have key : ∀ (l : List (Step S)) (E : Set (S × Bool)), ¬ Opposed E →
      l.foldl (lampStep d) (rule d c E) = rule d c (l.foldl sweep E) := by
    intro l
    induction l with
    | nil => intro E _; rfl
    | cons st l ih =>
      intro E hE
      have : ¬ Opposed (sweep E st) ∧ lampStep d (rule d c E) st = rule d c (sweep E st) := by
        cases st with
        | accept s b =>
          have all : ∀ x ∈ sweep E (.accept s b), x.2 = b := by
            rintro ⟨s', b'⟩ (⟨_, k⟩ | k)
            · have k : ¬ b' = !b := k
              cases b <;> cases b' <;> simp_all
            · have := congrArg Prod.snd (mem_singleton_iff.1 k); exact this
          exact ⟨not_opposed all, (sp.1 _ b ⟨(s, b), Or.inr rfl⟩ all).symm⟩
        | back b =>
          have sub : sweep E (.back b) ⊆ E := by rintro x (⟨a, _⟩ | a); exact a; exact a.elim
          refine ⟨fun ⟨⟨s, a⟩, s', a'⟩ => hE ⟨⟨s, sub a⟩, s', sub a'⟩, ?_⟩
          show takeBack d b _ = _
          rcases opposed_or E with rfl | h | ⟨a, hn, h⟩
          · have : sweep (∅ : Set (S × Bool)) (.back b) = ∅ := subset_empty_iff.1 sub
            rw [this, sp.2.1, takeBack_eq]; split <;> simp
          · exact absurd h hE
          · rw [sp.1 E a hn h, takeBack_eq]
            by_cases k : a = b
            · have : sweep E (.back b) = ∅ := by
                ext x; constructor
                · rintro (⟨m, n⟩ | m)
                  · exact absurd ((h x m).trans k) n
                  · exact m
                · exact fun m => m.elim
              rw [this, sp.2.1, ite_eq_left k]
            · have : sweep E (.back b) = E := subset_antisymm sub fun x hx =>
                .inl ⟨hx, fun m => k ((h x hx).symm.trans m)⟩
              rw [this, sp.1 E a hn h, ite_eq_right k]
      show l.foldl _ (lampStep d (rule d c E) st) = _
      rw [this.2]
      exact ih _ this.1
  have := key l ∅ (fun h => h.1.elim fun _ a => a)
  rwa [sp.2.1] at this

theorem rule_single (d c : Bool) {E : Set (S × Bool)} {b : Bool} (h : E.Nonempty)
    (k : ∀ x ∈ E, x.2 = b) : rule d c E = {b} := ((rule_spec d c (rule d c)).2 rfl).1 E b h k

/-- If accepting only adds, then accepting `c` and next the other value already separates them. -/
theorem direct_fails_adding (d c : Bool) (s s' : S) :
    accept (!c) (accept c {d}) = {!c} ∧ rule d c ({(s, c), (s', !c)} : Set (S × Bool)) = {c} := by
  refine ⟨rfl, ((rule_spec d c (rule d c)).2 rfl).2.2 _ ?_⟩
  cases c
  · exact ⟨⟨s', .inr rfl⟩, ⟨s, .inl rfl⟩⟩
  · exact ⟨⟨s, .inl rfl⟩, ⟨s', .inr rfl⟩⟩

/-- With two speakers, no way of updating the lamps alone follows one speaker's withdrawal. -/
theorem no_lamp_withdrawal (d c : Bool) {s s' : S} (hs : s ≠ s') :
    ¬ ∃ u : Set Bool → Set Bool, ∀ E : Set (S × Bool),
      rule d c (edit {(s, !d)} ∅ E) = u (rule d c E) := by
  rintro ⟨u, h⟩
  have h1 := h {(s, !d)}
  have h2 := h {(s, !d), (s', !d)}
  rw [rule_single d c (E := {(s, !d)}) (b := !d) ⟨_, rfl⟩ (by rintro _ rfl; rfl)] at h1
  rw [rule_single d c (E := {(s, !d), (s', !d)}) (b := !d) ⟨_, .inl rfl⟩
    (by rintro _ (rfl | rfl) <;> rfl), ← h1] at h2
  have e1 : edit {(s, !d)} ∅ {(s, !d)} = (∅ : Set (S × Bool)) := by simp [edit]
  rw [e1, rule_single d c (b := !d) ⟨(s', !d), Or.inl ⟨Or.inr rfl, by
    intro k; exact hs (congrArg Prod.fst (mem_singleton_iff.1 k)).symm⟩⟩ (by
      rintro x (⟨rfl | rfl, _⟩ | a)
      · rfl
      · rfl
      · exact a.elim)] at h2
  simp [rule] at h2

/-- If entries are only ever added, the lamps alone suffice iff `c ≠ d`. -/
theorem lamps_suffice_for_adding_iff [Nonempty S] (d c : Bool) :
    (∀ x : S × Bool, ∃ u : Set Bool → Set Bool, ∀ E, rule d c (insert x E) = u (rule d c E)) ↔
      c ≠ d := by
  classical
  constructor
  · rintro h rfl
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨u, h⟩ := h (s, !c)
    have h1 := h ∅
    have h2 := h {(s, c)}
    have o : Opposed (insert (s, !c) {(s, c)} : Set (S × Bool)) := by
      cases c
      · exact ⟨⟨s, .inl rfl⟩, ⟨s, .inr rfl⟩⟩
      · exact ⟨⟨s, .inr rfl⟩, ⟨s, .inl rfl⟩⟩
    have sp := (rule_spec c c (rule (S := S) c c)).2 rfl
    rw [sp.2.2 _ o, rule_single c c (b := c) ⟨_, rfl⟩ (by rintro _ rfl; rfl)] at h2
    rw [sp.2.1, ← h2, rule_single c c (b := !c) ⟨(s, !c), Or.inl rfl⟩
      (by rintro _ (rfl | a); rfl; exact a.elim)] at h1
    simp at h1
  · intro h
    have : c = !d := by cases c <;> cases d <;> simp_all
    subst this
    rintro ⟨s, b⟩
    by_cases hb : b = !d
    · refine ⟨fun _ => {!d}, fun E => ?_⟩
      rw [rule_ne, ite_eq_left ⟨s, .inl (by rw [hb])⟩]
    · refine ⟨id, fun E => ?_⟩
      have : (∃ s', (s', !d) ∈ insert (s, b) E) ↔ ∃ s', (s', !d) ∈ E := by
        refine exists_congr fun s' => ⟨?_, .inr⟩
        rintro (k | k)
        · exact absurd (congrArg Prod.snd k).symm hb
        · exact k
      simp only [id, rule_ne, this]
#print axioms run_single
#print axioms alike_iff
#print axioms Alike.not_matters
#print axioms alike_finite_iff
#print axioms infinite_fails
#print axioms display_faithful
#print axioms rule_spec
#print axioms display_proper_iff
#print axioms display_proper_iff_rules_agree
#print axioms display_alike_iff
#print axioms faithful_alike_iff
#print axioms rule_alike_same_iff
#print axioms rule_alike_diff_iff
#print axioms takeBack_eq
#print axioms direct_follows
#print axioms direct_fails_adding
#print axioms no_lamp_withdrawal
#print axioms lamps_suffice_for_adding_iff
end F4
