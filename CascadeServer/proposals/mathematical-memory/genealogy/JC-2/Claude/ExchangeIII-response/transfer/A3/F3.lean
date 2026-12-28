import Mathlib
set_option autoImplicit false
namespace F3
open Set Relation
variable {T M K : Type*}

/-- the entries in force: the least set with the asserted ones and those with a support inside -/
inductive Force (sup : T → Set (Set T)) (n : T → ℕ) : T → Prop
  | asserted {t} : 0 < n t → Force sup n t
  | supported {t} (S : Set T) : S ∈ sup t → (∀ u ∈ S, Force sup n u) → Force sup n t
def Direct (sup : T → Set (Set T)) (t u : T) : Prop := ∃ S ∈ sup t, u ∈ S
/-- `t` is downstream of `e` -/
def Down (sup : T → Set (Set T)) (e t : T) : Prop := ReflTransGen (Direct sup) t e
def cond (read : T → K → Set M) (c : T → Option K) (t : T) : Set M := {m | ∀ k, c t = some k → m ∈ read t k}
def family (M₀ : Set M) (sup : T → Set (Set T)) (n : T → ℕ) (c : T → Option K) (read : T → K → Set M) : Set M :=
  {m | m ∈ M₀ ∧ ∀ t, Force sup n t → m ∈ cond read c t}
def Warranted {A : Type*} (right : A → M → Prop) (F : Set M) (a : A) : Prop := ∀ m ∈ F, right a m

/-- One family lies in another iff it warrants all that the other does, whatever the answers. -/
theorem sub_iff_warrant (F F' : Set M) :
    F ⊆ F' ↔ ∀ (A : Type) (right : A → M → Prop) a, Warranted right F' a → Warranted right F a :=
  ⟨fun h _ _ _ w m hm => w m (h hm), fun h m hm => h Unit (fun _ x => x ∈ F') () (fun _ h => h) m hm⟩

open Classical in
noncomputable def ow (sup : T → Set (Set T)) (e : T) (c new : T → Option K) : T → Option K :=
  fun t => if Down sup e t then new t else c t
open Classical in
noncomputable def zero (sup : T → Set (Set T)) (e : T) (n : T → ℕ) : T → ℕ := fun t => if Down sup e t then 0 else n t

/-! Retract and add: entries `inl t` are the old ones, `inr t` the new premise made for `t`. -/
def supR (sup : T → Set (Set T)) : T ⊕ T → Set (Set (T ⊕ T))
  | .inl t => (fun S => Sum.inl '' S) '' sup t
  | .inr _ => ∅
open Classical in
noncomputable def nR (sup : T → Set (Set T)) (e : T) (n : T → ℕ) : T ⊕ T → ℕ
  | .inl t => zero sup e n t
  | .inr t => if Down sup e t ∧ Force sup n t then 1 else 0
def cR (c new : T → Option K) : T ⊕ T → Option K := Sum.elim c new
def rR (read : T → K → Set M) : T ⊕ T → K → Set M := Sum.elim read read
noncomputable def retract (M₀ : Set M) (sup : T → Set (Set T)) (e : T) (n : T → ℕ) (c new : T → Option K)
    (read : T → K → Set M) : Set M := family M₀ (supR sup) (nR sup e n) (cR c new) (rR read)

variable {sup : T → Set (Set T)} {e : T} {n : T → ℕ}

theorem force_zero_le {t : T} (h : Force sup (zero sup e n) t) : Force sup n t := by
  induction h with
  | asserted h => refine .asserted ?_; unfold zero at h; split_ifs at h; exacts [absurd h (lt_irrefl _), h]
  | supported S hS _ ih => exact .supported S hS ih
theorem force_off {t : T} (h : Force sup n t) (k : ¬ Down sup e t) : Force sup (zero sup e n) t := by
  induction h with
  | asserted h => exact .asserted (by simpa [zero, k] using h)
  | supported S hS _ ih => exact .supported S hS fun u hu => ih u hu fun d => k (.head ⟨S, hS, hu⟩ d)

/-- MAIN 0. Some downstream entry stays in force after the counts are set to zero
iff one has a support made of entries in force that are not downstream. -/
theorem survivor_iff : (∃ t, Down sup e t ∧ Force sup (zero sup e n) t) ↔
    ∃ t, Down sup e t ∧ ∃ S ∈ sup t, ∀ u ∈ S, ¬ Down sup e u ∧ Force sup n u := by
  constructor
  · rintro ⟨t, d, h⟩
    induction h with
    | asserted h => simp [zero, d] at h
    | @supported t S hS hf ih =>
      by_cases k : ∃ u ∈ S, Down sup e u
      · obtain ⟨u, hu, du⟩ := k; exact ih u hu du
      · push Not at k; exact ⟨t, d, S, hS, fun u hu => ⟨k u hu, force_zero_le (hf u hu)⟩⟩
  · rintro ⟨t, d, S, hS, h⟩
    exact ⟨t, d, .supported S hS fun u hu => force_off (h u hu).2 (h u hu).1⟩

theorem force_inl {m : T ⊕ T → ℕ} {t : T} : Force (supR sup) m (.inl t) ↔ Force sup (fun t => m (.inl t)) t := by
  constructor
  · intro h
    generalize hx : (Sum.inl t : T ⊕ T) = x at h
    induction h generalizing t with
    | asserted h => subst hx; exact .asserted h
    | supported S hS _ ih =>
      subst hx; obtain ⟨S, hS, rfl⟩ := hS
      exact .supported S hS fun u hu => ih _ ⟨u, hu, rfl⟩ rfl
  · intro h
    induction h with
    | asserted h => exact .asserted h
    | supported S hS _ ih => exact .supported _ ⟨S, hS, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact ih u hu)
theorem force_inr {m : T ⊕ T → ℕ} {t : T} : Force (supR sup) m (.inr t) ↔ 0 < m (.inr t) := by
  constructor
  · intro h; cases h with
    | asserted h => exact h
    | supported S hS => exact hS.elim
  · exact .asserted

variable (M₀ : Set M) (c new : T → Option K) (read : T → K → Set M)

/-- the family after retracting and adding, spelt out -/
theorem mem_retract (m : M) : m ∈ retract M₀ sup e n c new read ↔ m ∈ M₀ ∧
    (∀ t, ¬ Down sup e t → Force sup n t → m ∈ cond read c t) ∧
    (∀ t, Down sup e t → Force sup (zero sup e n) t → m ∈ cond read c t) ∧
    ∀ t, Down sup e t → Force sup n t → m ∈ cond read new t := by
  refine and_congr_right fun _ => ?_
  rw [Sum.forall]
  have a : ∀ t, Force (supR sup) (nR sup e n) (.inl t) ↔ Force sup (zero sup e n) t := fun t => force_inl
  have b : ∀ t, Force (supR sup) (nR sup e n) (.inr t) ↔ Down sup e t ∧ Force sup n t := fun t => by
    rw [force_inr]; by_cases h : Down sup e t ∧ Force sup n t <;> simp [nR, h]
  simp only [a, b]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun t k f => h1 t (force_off f k), fun t _ f => h1 t f, fun t d f => h2 t ⟨d, f⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t f => ?_, fun t f => h3 t f.1 f.2⟩
    by_cases d : Down sup e t
    exacts [h2 t d f, h1 t d (force_zero_le f)]

theorem mem_overwrite (m : M) : m ∈ family M₀ sup n (ow sup e c new) read ↔ m ∈ M₀ ∧
    (∀ t, ¬ Down sup e t → Force sup n t → m ∈ cond read c t) ∧
    ∀ t, Down sup e t → Force sup n t → m ∈ cond read new t := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    exact ⟨fun t d f => by simpa [cond, ow, d] using h t f, fun t d f => by simpa [cond, ow, d] using h t f⟩
  · rintro ⟨h1, h2⟩ t f
    by_cases d : Down sup e t
    · simpa [cond, ow, d] using h2 t d f
    · simpa [cond, ow, d] using h1 t d f

/-- MAIN 1. Retracting and adding gives the overwritten family, cut down by the old conditions of the downstream entries that
are still in force. -/
theorem retract_eq : retract M₀ sup e n c new read = family M₀ sup n (ow sup e c new) read ∩
    {m | ∀ t, Down sup e t → Force sup (zero sup e n) t → m ∈ cond read c t} := by
  ext m; rw [mem_inter_iff, mem_retract, mem_overwrite]; simp only [mem_setOf_eq]; tauto

theorem retract_sub : retract M₀ sup e n c new read ⊆ family M₀ sup n (ow sup e c new) read := by
  rw [retract_eq]; exact inter_subset_left

/-- For all new contents at once: the rest of the state must already imply the old conditions that stay. -/
theorem agree_all_new_iff :
    (∀ new : T → Option K, retract M₀ sup e n c new read = family M₀ sup n (ow sup e c new) read) ↔
      ∀ m ∈ M₀, (∀ t, ¬ Down sup e t → Force sup n t → m ∈ cond read c t) →
        ∀ t, Down sup e t → Force sup (zero sup e n) t → m ∈ cond read c t := by
  constructor
  · intro h m hm k
    have : m ∈ family M₀ sup n (ow sup e c fun _ => none) read :=
      (mem_overwrite _ _ _ _ _).2 ⟨hm, k, fun t _ _ => by simp [cond]⟩
    rw [← h] at this
    exact ((mem_retract _ _ _ _ _).1 this).2.2.1
  · intro h new
    rw [retract_eq, inter_eq_left]
    intro m hm
    have := (mem_overwrite _ _ _ _ _).1 hm
    exact h m this.1 this.2.1

/-- MAIN 2. The two ways agree whatever the contents and readings iff no downstream entry has a support made of entries in
force that are not downstream. -/
theorem agree_always_iff [Nonempty K] (hM : M₀.Nonempty) :
    (∀ (c new : T → Option K) (read : T → K → Set M),
      retract M₀ sup e n c new read = family M₀ sup n (ow sup e c new) read) ↔
      ¬ ∃ t, Down sup e t ∧ ∃ S ∈ sup t, ∀ u ∈ S, ¬ Down sup e u ∧ Force sup n u := by
  classical
  rw [← survivor_iff]
  constructor
  · rintro h ⟨t, d, f⟩
    obtain ⟨k⟩ := ‹Nonempty K›
    obtain ⟨m, hm⟩ := hM
    have := (agree_all_new_iff (sup := sup) (e := e) (n := n) M₀ (fun t => if Down sup e t then some k else none)
      (fun _ _ => (∅ : Set M))).1 (fun new => h _ new _) m hm (fun t d _ => by simp [cond, d]) t d f
    simp [cond, d] at this
  · intro h c new read
    rw [retract_eq, inter_eq_left]
    exact fun m _ t d f => (h ⟨t, d, f⟩).elim

/-- Smallest difference with no empty support: `true` rests on `false`; both ways are redone at `true`. -/
theorem two_entries : let sup : Bool → Set (Set Bool) := fun t => {S | t = true ∧ S = {false}}
    let c : Bool → Option Bool := fun t => if t then some true else none
    let read : Bool → Bool → Set Bool := fun _ k => {k}
    family univ sup (fun _ => 1) (ow sup true c fun _ => some false) read = {false} ∧
    retract univ sup true (fun _ => 1) c (fun _ => some false) read = ∅ := by
  intro sup c read
  have d0 : ¬ Down sup true false := fun h => by
    rcases ReflTransGen.cases_head h with h | ⟨u, ⟨S, ⟨h, -⟩, -⟩, -⟩ <;> simp at h
  have d1 : Down sup true true := .refl
  have f : ∀ t, Force sup (fun _ => 1) t := fun t => .asserted one_pos
  have O : family univ sup (fun _ => 1) (ow sup true c fun _ => some false) read = {false} := by
    ext m; rw [mem_overwrite]; constructor
    · rintro ⟨-, -, h⟩; exact h true d1 (f _) _ rfl
    · rintro rfl; refine ⟨trivial, fun t d _ => ?_, fun t _ _ k hk => ?_⟩
      · cases t; · simp [cond, c]
        · exact absurd d1 d
      · obtain rfl := Option.some.inj hk; rfl
  refine ⟨O, ?_⟩
  rw [retract_eq, O]
  ext m; simp only [mem_inter_iff, mem_singleton_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
  rintro ⟨rfl, h⟩
  have := h true d1 (.supported {false} ⟨rfl, rfl⟩ fun u hu => by
    obtain rfl : u = false := hu
    exact force_off (f _) d0) true rfl
  exact absurd this (by simp [read])

/-! ### Redoing twice -/
/-- Overwriting again replaces the first overwriting. -/
theorem overwrite_twice (new' : T → Option K) : ow sup e (ow sup e c new) new' = ow sup e c new' := by
  funext t; unfold ow; split_ifs <;> rfl
/-- so it can be undone -/
theorem overwrite_undo : ow sup e (ow sup e c new) c = c := by funext t; unfold ow; split_ifs <;> rfl

theorem down_inl {t : T} : Down (supR sup) (.inl e) (.inl t) ↔ Down sup e t := by
  constructor
  · intro h
    generalize hx : (Sum.inl t : T ⊕ T) = x at h
    induction h using ReflTransGen.head_induction_on generalizing t with
    | refl => obtain rfl := Sum.inl.inj hx; exact .refl
    | head h _ ih =>
      subst hx; obtain ⟨_, ⟨S, hS, rfl⟩, ⟨u, hu, rfl⟩⟩ := h
      exact .head ⟨S, hS, hu⟩ (ih rfl)
  · intro h
    exact h.lift Sum.inl fun a b ⟨S, hS, hb⟩ => ⟨_, ⟨S, hS, rfl⟩, ⟨b, hb, rfl⟩⟩
theorem not_down_inr {t : T} : ¬ Down (supR sup) (.inl e) (.inr t) := fun h => by
  rcases ReflTransGen.cases_head h with h | ⟨u, ⟨S, h, -⟩, -⟩
  · cases h
  · exact (h : S ∈ (∅ : Set (Set (T ⊕ T)))).elim

/-- MAIN 3. Retracting and adding twice at `e`: all of the first new contents stay, and the second new contents
count only for the downstream entries that stayed in force the first time. -/
theorem retract_twice (new' : T ⊕ T → Option K) :
    retract M₀ (supR sup) (.inl e) (nR sup e n) (cR c new) new' (rR read) =
      retract M₀ sup e n c new read ∩
        {m | ∀ t, Down sup e t → Force sup (zero sup e n) t → m ∈ cond read (fun t => new' (.inl t)) t} := by
  have z : Force sup (fun t => zero (supR sup) (.inl e) (nR sup e n) (.inl t)) = Force sup (zero sup e n) := by
    congr 1; funext t; by_cases d : Down sup e t <;> simp [zero, nR, down_inl, d]
  have b : ∀ t, Force (supR sup) (nR sup e n) (.inr t) ↔ Down sup e t ∧ Force sup n t := fun t => by
    rw [force_inr]; by_cases h : Down sup e t ∧ Force sup n t <;> simp [nR, h]
  have a : ∀ t, Force (supR sup) (nR sup e n) (.inl t) ↔ Force sup (zero sup e n) t := fun t => force_inl
  ext m
  rw [mem_inter_iff, mem_retract, mem_retract]
  simp only [Sum.forall, down_inl, not_down_inr, force_inl (m := zero _ _ _), z, a, b, mem_setOf_eq, not_false_eq_true,
    forall_true_left, false_imp_iff, implies_true, and_true]
  have e1 : ∀ t, m ∈ cond (rR read) (cR c new) (.inl t) ↔ m ∈ cond read c t := fun t => Iff.rfl
  have e2 : ∀ t, m ∈ cond (rR read) (cR c new) (.inr t) ↔ m ∈ cond read new t := fun t => Iff.rfl
  have e3 : ∀ t, m ∈ cond (rR read) new' (.inl t) ↔ m ∈ cond read (fun t => new' (.inl t)) t := fun t => Iff.rfl
  simp only [e1, e2, e3]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h0, fun t d f => h1 t d (force_off f d), h3, fun t d f => h2 t ⟨d, f⟩⟩, h4⟩
  · rintro ⟨⟨h0, h1, h3, h2⟩, h4⟩
    exact ⟨h0, ⟨fun t d f => h1 t d (force_zero_le f), fun t f => h2 t f.1 f.2⟩, h3, h4⟩

/-- If nothing downstream stayed in force, a second redoing changes nothing at all. -/
theorem second_idle (h : ¬ ∃ t, Down sup e t ∧ Force sup (zero sup e n) t) (new' : T ⊕ T → Option K) :
    retract M₀ (supR sup) (.inl e) (nR sup e n) (cR c new) new' (rR read) = retract M₀ sup e n c new read := by
  rw [retract_twice, inter_eq_left]; exact fun m _ t d f => (h ⟨t, d, f⟩).elim

/-! ### Stored and computed -/
section Compute
variable (sup) (comp : T → Prop)
/-- a rule that looks only at what the entry rests on directly -/
def Local (rule : T → (T → Option K) → Option K) : Prop :=
  ∀ t, comp t → ∀ c c', (∀ u, Direct sup t u → c u = c' u) → rule t c = rule t c'
def Contents (rule : T → (T → Option K) → Option K) (st c : T → Option K) : Prop :=
  ∀ t, (¬ comp t → c t = st t) ∧ (comp t → c t = rule t c)
/-- a chain from `t` down to the stored entry `e` in which all entries but `e` are computed -/
def Feeds (e t : T) : Prop := ¬ comp e ∧ ReflTransGen (fun t u => comp t ∧ Direct sup t u) t e
variable {sup comp}

theorem Feeds.down {e t : T} (h : Feeds sup comp e t) : Down sup e t := ReflTransGen.mono (fun _ _ h => h.2) _ _ h.2

/-- MAIN 4. A revision at `e` can change the content of `t` only if `e` feeds `t`. -/
theorem changed_feeds (wf : WellFounded fun u t => Direct sup t u) {rule : T → (T → Option K) → Option K}
    (hl : Local sup comp rule) {st st' c c' : T → Option K} (h : Contents comp rule st c) (h' : Contents comp rule st' c')
    (hs : ∀ t, t ≠ e → st t = st' t) (t : T) (ne : c t ≠ c' t) : Feeds sup comp e t := by
  induction t using wf.induction with
  | _ t ih =>
    by_cases k : comp t
    · have : ∃ u, Direct sup t u ∧ c u ≠ c' u := by
        by_contra q; push Not at q
        exact ne (by rw [(h t).2 k, (h' t).2 k]; exact hl t k _ _ q)
      obtain ⟨u, d, n⟩ := this
      have := ih u d n
      exact ⟨this.1, .head ⟨k, d⟩ this.2⟩
    · by_cases q : t = e
      · subst q; exact ⟨k, .refl⟩
      · exact absurd (by rw [(h t).1 k, (h' t).1 k, hs t q]) ne

theorem contents_unique (wf : WellFounded fun u t => Direct sup t u) {rule : T → (T → Option K) → Option K}
    (hl : Local sup comp rule) {st c c' : T → Option K} (h : Contents comp rule st c) (h' : Contents comp rule st c') :
    c = c' := by
  funext t
  induction t using wf.induction with
  | _ t ih =>
    by_cases k : comp t
    · rw [(h t).2 k, (h' t).2 k]; exact hl t k _ _ ih
    · rw [(h t).1 k, (h' t).1 k]

/-- MAIN 5. Recomputing has exactly one result. -/
theorem contents_exists_unique (wf : WellFounded fun u t => Direct sup t u) {rule : T → (T → Option K) → Option K}
    (hl : Local sup comp rule) (st : T → Option K) : ∃! c, Contents comp rule st c := by
  classical
  let F : (t : T) → ((u : T) → Direct sup t u → Option K) → Option K := fun t g =>
    if comp t then rule t (fun u => if d : Direct sup t u then g u d else none) else st t
  have fx : ∀ t, wf.fix F t = F t fun u _ => wf.fix F u := fun t => wf.fix_eq F t
  have : Contents comp rule st (wf.fix F) := by
    refine fun t => ⟨fun k => ?_, fun k => ?_⟩
    · rw [fx]; simp [F, k]
    · rw [fx]; simp only [F, k, ite_true]
      exact hl t k _ _ fun u d => by simp [d]
  exact ⟨_, this, fun c h => contents_unique wf hl h this⟩

/-- MAIN 6. The bound is exact: if `e` feeds `t`, some rules and some revision of what is stored at `e` change `t`. -/
theorem feeds_sharp [Nonempty K] {t : T} (h : Feeds sup comp e t) :
    ∃ (rule : T → (T → Option K) → Option K) (st st' c c' : T → Option K), Local sup comp rule ∧
      Contents comp rule st c ∧ Contents comp rule st' c' ∧ (∀ u, u ≠ e → st u = st' u) ∧ c t ≠ c' t := by
  classical
  obtain ⟨k⟩ := ‹Nonempty K›
  refine ⟨fun t c => if ∃ u, Direct sup t u ∧ c u = some k then some k else none, fun _ => none,
    fun u => if u = e then some k else none, fun _ => none, fun u => if Feeds sup comp e u then some k else none,
    fun t _ c c' q => ?_, fun t => ⟨fun _ => rfl, fun _ => by simp⟩, fun t => ⟨fun q => ?_, fun q => ?_⟩,
    fun u hu => by simp [hu], by simp [h]⟩
  · have : (∃ u, Direct sup t u ∧ c u = some k) ↔ ∃ u, Direct sup t u ∧ c' u = some k :=
      exists_congr fun u => and_congr_right fun d => by rw [q u d]
    simp only [this]
  · have : Feeds sup comp e t ↔ t = e := by
      constructor
      · rintro ⟨-, p⟩
        rcases ReflTransGen.cases_head p with p | ⟨_, p, -⟩; exacts [p, absurd p.1 q]
      · rintro rfl; exact ⟨q, .refl⟩
    simp only [this]
  · have : Feeds sup comp e t ↔ ∃ u, Direct sup t u ∧ (if Feeds sup comp e u then some k else none) = some k := by
      constructor
      · rintro ⟨n, p⟩
        rcases ReflTransGen.cases_head p with rfl | ⟨u, a, p⟩
        exacts [absurd q n, ⟨u, a.2, by simp [show Feeds sup comp e u from ⟨n, p⟩]⟩]
      · rintro ⟨u, d, p⟩
        have : Feeds sup comp e u := by by_contra n; simp [n] at p
        exact ⟨this.1, .head ⟨q, d⟩ this.2⟩
    exact if_congr this rfl rfl

/-- Recomputing is overwriting with the recomputed contents. -/
theorem recompute_is_overwrite (wf : WellFounded fun u t => Direct sup t u) {rule : T → (T → Option K) → Option K}
    (hl : Local sup comp rule) {st st' c c' : T → Option K} (h : Contents comp rule st c) (h' : Contents comp rule st' c')
    (hs : ∀ t, t ≠ e → st t = st' t) : ow sup e c c' = c' := by
  funext t; unfold ow; split_ifs with d
  · rfl
  · by_contra ne; exact d (changed_feeds wf hl h h' hs t ne).down

/-- An entry resting on itself: two results from the same stored contents. -/
theorem loop_two : let sup : Unit → Set (Set Unit) := fun _ => {univ}
    let rule : Unit → (Unit → Option Unit) → Option Unit := fun _ c => c ()
    Local sup (fun _ => True) rule ∧ Contents (fun _ => True) rule (fun _ => none) (fun _ => none) ∧
      Contents (fun _ => True) rule (fun _ => none) (fun _ => some ()) := by
  intro sup rule
  exact ⟨fun _ _ _ _ h => h () ⟨univ, rfl, trivial⟩, fun _ => ⟨fun h => absurd trivial h, fun _ => rfl⟩,
    fun _ => ⟨fun h => absurd trivial h, fun _ => rfl⟩⟩
end Compute
end F3
open F3
#print axioms sub_iff_warrant
#print axioms survivor_iff
#print axioms mem_retract
#print axioms retract_eq
#print axioms retract_sub
#print axioms agree_all_new_iff
#print axioms agree_always_iff
#print axioms two_entries
#print axioms overwrite_twice
#print axioms overwrite_undo
#print axioms retract_twice
#print axioms second_idle
#print axioms changed_feeds
#print axioms contents_exists_unique
#print axioms feeds_sharp
#print axioms recompute_is_overwrite
#print axioms loop_two
