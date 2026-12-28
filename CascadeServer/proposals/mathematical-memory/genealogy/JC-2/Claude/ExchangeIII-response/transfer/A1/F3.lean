import Mathlib.Logic.Relation
import Mathlib.Data.Set.Image
import Mathlib.Order.OrderIsoNat
open Set
namespace F3
variable {E C M A : Type*}

def Rests (Sup : E → Set (Set E)) (t u : E) : Prop := ∃ S ∈ Sup t, u ∈ S
def Down (Sup : E → Set (Set E)) (e t : E) : Prop := Relation.ReflTransGen (Rests Sup) t e
/-- entries in force: the least set with the two closure properties -/
inductive Force (Sup : E → Set (Set E)) (n : E → ℕ) : E → Prop
  | asserted {t} : 0 < n t → Force Sup n t
  | supported {t} (S : Set E) : S ∈ Sup t → (∀ u ∈ S, Force Sup n u) → Force Sup n t
structure State (E C M : Type*) where
  count : E → ℕ
  content : E → Option C
  reading : E → C → Set M
def Cond (st : State E C M) (t : E) : Set M := {m | ∀ c, st.content t = some c → m ∈ st.reading t c}
def Family (Sup : E → Set (Set E)) (M₀ : Set M) (st : State E C M) : Set M :=
  {m | m ∈ M₀ ∧ ∀ t, Force Sup st.count t → m ∈ Cond st t}
def Warranted (right : M → A → Prop) (F : Set M) (a : A) : Prop := ∀ m ∈ F, right m a

theorem Down.step {Sup : E → Set (Set E)} {e t u : E} {S : Set E} (h : S ∈ Sup t) (hu : u ∈ S)
    (d : Down Sup e u) : Down Sup e t := .head ⟨S, h, hu⟩ d

/-- Changing counts downstream of `e` changes nothing about being in force elsewhere. -/
theorem force_off_down (Sup : E → Set (Set E)) (e : E) {n n' : E → ℕ}
    (h : ∀ t, ¬ Down Sup e t → n t = n' t) {t : E} (ht : ¬ Down Sup e t) :
    Force Sup n t ↔ Force Sup n' t := by
  have key : ∀ {n n' : E → ℕ}, (∀ t, ¬ Down Sup e t → n t = n' t) → ∀ t, Force Sup n t →
      ¬ Down Sup e t → Force Sup n' t := by
    intro n n' h t f
    induction f with
    | asserted p => exact fun d => .asserted (h _ d ▸ p)
    | supported S hS _ ih => exact fun d => .supported S hS fun u hu => ih u hu fun k => d (k.step hS hu)
  exact ⟨fun f => key h t f ht, fun f => key (fun t a => (h t a).symm) t f ht⟩

theorem force_mono (Sup : E → Set (Set E)) {n n' : E → ℕ} (h : ∀ t, 0 < n t → 0 < n' t) {t : E}
    (f : Force Sup n t) : Force Sup n' t := by
  induction f with
  | asserted p => exact .asserted (h _ p)
  | supported S hS _ ih => exact .supported S hS ih

open Classical in
/-- counts after setting everything downstream of `e` to zero -/
noncomputable def zeroed (Sup : E → Set (Set E)) (e : E) (n : E → ℕ) (t : E) : ℕ :=
  if Down Sup e t then 0 else n t

open Classical in
noncomputable def overwrite (Sup : E → Set (Set E)) (e : E) (new : E → Option C)
    (st : State E C M) : State E C M :=
  { st with content := fun t => if Down Sup e t then new t else st.content t }

/-- supports after adding a separate premise `inr t` beside each entry -/
def SupAdd (Sup : E → Set (Set E)) : E ⊕ E → Set (Set (E ⊕ E))
  | .inl t => image Sum.inl '' Sup t
  | .inr _ => ∅

open Classical in
noncomputable def retractAdd (Sup : E → Set (Set E)) (e : E) (new : E → Option C)
    (st : State E C M) : State (E ⊕ E) C M where
  count | .inl t => zeroed Sup e st.count t
        | .inr t => if Down Sup e t ∧ Force Sup st.count t then 1 else 0
  content | .inl t => st.content t
          | .inr t => new t
  reading | .inl t => st.reading t
          | .inr t => st.reading t

theorem force_inl (Sup : E → Set (Set E)) (e : E) (new : E → Option C) (st : State E C M) (t : E) :
    Force (SupAdd Sup) (retractAdd Sup e new st).count (.inl t) ↔
      Force Sup (zeroed Sup e st.count) t := by
  constructor
  · generalize hx : (Sum.inl t : E ⊕ E) = x
    intro f
    induction f generalizing t with
    | asserted p => subst hx; exact .asserted p
    | supported S hS _ ih =>
      subst hx
      obtain ⟨S, hS, rfl⟩ := hS
      exact .supported S hS fun u hu => ih _ ⟨u, hu, rfl⟩ u rfl
  · intro f
    induction f with
    | asserted p => exact .asserted p
    | supported S hS _ ih =>
      exact .supported (Sum.inl '' S) ⟨S, hS, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact ih u hu)

theorem force_inr (Sup : E → Set (Set E)) (e : E) (new : E → Option C) (st : State E C M) (t : E) :
    Force (SupAdd Sup) (retractAdd Sup e new st).count (.inr t) ↔
      Down Sup e t ∧ Force Sup st.count t := by
  constructor
  · rintro (p | ⟨S, hS, _⟩)
    · by_contra h
      simp [retractAdd, h] at p
    · exact absurd hS (notMem_empty _)
  · intro h
    exact .asserted (by simp [retractAdd, h])

/-- Retract-and-add is overwrite cut down by the old conditions of the downstream entries
that stay in force without any count of their own. -/
theorem retract_family (Sup : E → Set (Set E)) (M₀ : Set M) (e : E) (new : E → Option C)
    (st : State E C M) :
    Family (SupAdd Sup) M₀ (retractAdd Sup e new st) =
      Family Sup M₀ (overwrite Sup e new st) ∩
        {m | ∀ t, Down Sup e t → Force Sup (zeroed Sup e st.count) t → m ∈ Cond st t} := by
  have off : ∀ t, ¬ Down Sup e t → (Force Sup (zeroed Sup e st.count) t ↔ Force Sup st.count t) :=
    fun t ht => force_off_down Sup e (fun t h => by simp [zeroed, h]) ht
  ext m
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, fun t ht c hc => ?_⟩, fun t _ f => h (.inl t) ((force_inl ..).2 f)⟩
    by_cases d : Down Sup e t
    · exact h (.inr t) ((force_inr ..).2 ⟨d, ht⟩) c (show new t = some c by simpa [overwrite, d] using hc)
    · exact h (.inl t) ((force_inl ..).2 ((off t d).2 ht)) c (show st.content t = some c by simpa [overwrite, d] using hc)
  · rintro ⟨⟨h0, h⟩, h'⟩
    refine ⟨h0, ?_⟩
    rintro (t | t) f c hc
    · rw [force_inl] at f
      by_cases d : Down Sup e t
      · exact h' t d f c hc
      · refine h t ((off t d).1 f) c ?_
        have : st.content t = some c := hc
        simpa [overwrite, d] using this
    · rw [force_inr] at f
      refine h t f.2 c ?_
      have : new t = some c := hc
      simpa [overwrite, f.1] using this

theorem retract_subset (Sup : E → Set (Set E)) (M₀ : Set M) (e : E) (new : E → Option C)
    (st : State E C M) : Family (SupAdd Sup) M₀ (retractAdd Sup e new st) ⊆
      Family Sup M₀ (overwrite Sup e new st) := by
  rw [retract_family]; exact inter_subset_left

/-- situations allowed by the entries in force that are not downstream of `e` -/
def OffFamily (Sup : E → Set (Set E)) (M₀ : Set M) (e : E) (st : State E C M) : Set M :=
  {m | m ∈ M₀ ∧ ∀ t, ¬ Down Sup e t → Force Sup st.count t → m ∈ Cond st t}

theorem overwrite_none (Sup : E → Set (Set E)) (M₀ : Set M) (e : E) (st : State E C M) :
    Family Sup M₀ (overwrite Sup e (fun _ => none) st) = OffFamily Sup M₀ e st := by
  ext m
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun t d f c hc => h t f c (by simpa [overwrite, d] using hc)⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun t f c hc => ?_⟩
    by_cases d : Down Sup e t
    · simp [overwrite, d] at hc
    · exact h t d f c (by simpa [overwrite, d] using hc)

theorem overwrite_subset_off (Sup : E → Set (Set E)) (M₀ : Set M) (e : E) (new : E → Option C)
    (st : State E C M) : Family Sup M₀ (overwrite Sup e new st) ⊆ OffFamily Sup M₀ e st :=
  fun _ ⟨h0, h⟩ => ⟨h0, fun t d f c hc => h t f c (by simpa [overwrite, d] using hc)⟩

/-- The two ways agree for every choice of new contents iff each leftover condition was already implied. -/
theorem agree_all_iff (Sup : E → Set (Set E)) (M₀ : Set M) (e : E) (st : State E C M) :
    (∀ new : E → Option C, Family (SupAdd Sup) M₀ (retractAdd Sup e new st) =
        Family Sup M₀ (overwrite Sup e new st)) ↔
      ∀ t, Down Sup e t → Force Sup (zeroed Sup e st.count) t → OffFamily Sup M₀ e st ⊆ Cond st t := by
  constructor
  · intro h t d f m hm
    have := h (fun _ => none)
    rw [retract_family, overwrite_none, inter_eq_left] at this
    exact this hm t d f
  · intro h new
    rw [retract_family, inter_eq_left]
    exact fun m hm t d f => h t d f (overwrite_subset_off Sup M₀ e new st hm)

/-- When is anything downstream left in force after the counts are set to zero? -/
theorem leftover_iff (Sup : E → Set (Set E)) (e : E) (n : E → ℕ) :
    (∃ t, Down Sup e t ∧ Force Sup (zeroed Sup e n) t) ↔
      ∃ t, Down Sup e t ∧ ∃ S ∈ Sup t, ∀ u ∈ S, ¬ Down Sup e u ∧ Force Sup n u := by
  have off : ∀ t, ¬ Down Sup e t → (Force Sup (zeroed Sup e n) t ↔ Force Sup n t) :=
    fun t ht => force_off_down Sup e (fun t h => by simp [zeroed, h]) ht
  constructor
  · rintro ⟨t, d, f⟩
    induction f with
    | asserted p => simp [zeroed, d] at p
    | @supported t S hS hf ih =>
      by_cases k : ∃ u ∈ S, Down Sup e u
      · obtain ⟨u, hu, du⟩ := k
        exact ih u hu du
      · push Not at k
        exact ⟨t, d, S, hS, fun u hu => ⟨k u hu, (off u (k u hu)).1 (hf u hu)⟩⟩
  · rintro ⟨t, d, S, hS, h⟩
    exact ⟨t, d, .supported S hS fun u hu => (off u (h u hu).1).2 (h u hu).2⟩

/-- Smallest disagreement: one entry with the empty support. Overwrite leaves one situation,
retract-and-add none. -/
theorem disagree_example : ∃ (Sup : Unit → Set (Set Unit)) (st : State Unit Bool Bool)
    (new : Unit → Option Bool), Family Sup univ (overwrite Sup () new st) = {false} ∧
      Family (SupAdd Sup) univ (retractAdd Sup () new st) = ∅ := by
  have d : Down (fun _ : Unit => ({∅} : Set (Set Unit))) () () := .refl
  have f : ∀ n, Force (fun _ : Unit => ({∅} : Set (Set Unit))) n () :=
    fun n => .supported ∅ rfl (fun _ h => absurd h (notMem_empty _))
  have ho : Family (fun _ : Unit => ({∅} : Set (Set Unit))) univ
      (overwrite (fun _ => {∅}) () (fun _ => some false)
        (⟨fun _ => 0, fun _ => some true, fun _ b => {b}⟩ : State Unit Bool Bool)) = {false} := by
    ext m
    constructor
    · intro h
      exact h.2 () (f _) false (by simp [overwrite, d])
    · rintro rfl
      exact ⟨trivial, fun t _ c hc => by simp [overwrite, d] at hc; simp [overwrite, hc]⟩
  refine ⟨fun _ => {∅}, ⟨fun _ => 0, fun _ => some true, fun _ b => {b}⟩, fun _ => some false, ho, ?_⟩
  rw [retract_family, ho]
  ext m
  simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro rfl h
  have : false = true := h () d (f _) true rfl
  exact absurd this (by simp)

/-- One family lies in another iff, whatever counts as right, it warrants every answer the other does. -/
theorem subset_iff_warrants (F F' : Set M) :
    F ⊆ F' ↔ ∀ right : M → Unit → Prop, Warranted right F' () → Warranted right F () :=
  ⟨fun h _ w m hm => w m (h hm), fun h => h (fun m _ => m ∈ F') fun _ a => a⟩

/-- An answer outlasts every overwriting downstream of `e` iff the rest warrants it. -/
theorem outlasts_overwrite_iff (Sup : E → Set (Set E)) (M₀ : Set M) (e : E) (st : State E C M)
    (right : M → A → Prop) (a : A) :
    (∀ new : E → Option C, Warranted right (Family Sup M₀ (overwrite Sup e new st)) a) ↔
      Warranted right (OffFamily Sup M₀ e st) a :=
  ⟨fun h => overwrite_none Sup M₀ e st ▸ h (fun _ => none),
    fun h new m hm => h m (overwrite_subset_off Sup M₀ e new st hm)⟩

/-! ### stored and computed -/
open Classical in
/-- `c` is the table of contents given by the stored contents `val` and the rules. -/
def Coherent (Sup : E → Set (Set E)) (stored : Set E) (val : E → Option C)
    (rule : ∀ t, ({u // Rests Sup t u} → Option C) → Option C) (c : E → Option C) : Prop :=
  ∀ t, c t = if t ∈ stored then val t else rule t fun u => c u

def NoChain (Sup : E → Set (Set E)) : Prop := ¬ ∃ f : ℕ → E, ∀ i, Rests Sup (f i) (f (i + 1))

theorem NoChain.wf {Sup : E → Set (Set E)} (h : NoChain Sup) :
    WellFounded fun u t => Rests Sup t u := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun ⟨f, hf⟩ => h ⟨f, hf⟩⟩

theorem contents_unique_exists {Sup : E → Set (Set E)} (h : NoChain Sup) (stored : Set E)
    (val : E → Option C) (rule : ∀ t, ({u // Rests Sup t u} → Option C) → Option C) :
    ∃! c, Coherent Sup stored val rule c := by
  classical
  refine ⟨h.wf.fix fun t ih => if t ∈ stored then val t else rule t fun u => ih u u.2, ?_, ?_⟩
  · intro t
    rw [h.wf.fix_eq]
  · intro c hc
    funext t
    induction t using h.wf.induction with
    | _ t ih =>
      rw [h.wf.fix_eq, hc t]
      congr 2
      funext u
      exact ih u u.2

/-- A change of what is stored at `e` reaches only the entries downstream of `e`. -/
theorem contents_off_down {Sup : E → Set (Set E)} (h : NoChain Sup) {stored : Set E}
    {val val' : E → Option C} {rule : ∀ t, ({u // Rests Sup t u} → Option C) → Option C}
    {c c' : E → Option C} (hc : Coherent Sup stored val rule c) (hc' : Coherent Sup stored val' rule c')
    {e : E} (hv : ∀ t, t ≠ e → val t = val' t) {t : E} (ht : ¬ Down Sup e t) : c t = c' t := by
  induction t using h.wf.induction with
  | _ t ih =>
    rw [hc t, hc' t, hv t (fun k => ht (k ▸ .refl))]
    congr 2
    funext u
    exact ih u u.2 fun k => ht (.head u.2 k)

/-- If `e` is computed, or its content comes out the same, no content changes at all. -/
theorem contents_same {Sup : E → Set (Set E)} (h : NoChain Sup) {stored : Set E}
    {val val' : E → Option C} {rule : ∀ t, ({u // Rests Sup t u} → Option C) → Option C}
    {c c' : E → Option C} (hc : Coherent Sup stored val rule c) (hc' : Coherent Sup stored val' rule c')
    {e : E} (hv : ∀ t, t ≠ e → val t = val' t) (he : e ∉ stored ∨ c e = c' e) : c = c' := by
  funext t
  induction t using h.wf.induction with
  | _ t ih =>
    by_cases k : t = e ∧ c e = c' e
    · rw [k.1, k.2]
    · rw [hc t, hc' t]
      have : (fun u : {u // Rests Sup t u} => c u) = (fun u : {u // Rests Sup t u} => c' u) :=
        funext fun u => ih u u.2
      rw [this]
      by_cases s : t ∈ stored
      · rw [hv t]
        rintro rfl
        rcases he with he | he
        · exact he s
        · exact k ⟨rfl, he⟩
      · rw [ite_eq_right s, ite_eq_right s]

/-- Which answers outlast every revision at a computed entry `e`. The state after a revision has
any counts `n`, some coherent table `c'`, and readings `r'` equal to the old ones except at `e`. -/
theorem outlasts_revision_computed_iff {Sup : E → Set (Set E)} (h : NoChain Sup) (M₀ : Set M)
    {stored : Set E} {val : E → Option C}
    {rule : ∀ t, ({u // Rests Sup t u} → Option C) → Option C} (st : State E C M)
    (hc : Coherent Sup stored val rule st.content) {e : E} (he : e ∉ stored)
    (right : M → A → Prop) (a : A) :
    (∀ (n : E → ℕ) (val' c' : E → Option C) (r' : E → C → Set M), (∀ t, t ≠ e → val t = val' t) →
        Coherent Sup stored val' rule c' → (∀ t, t ≠ e → r' t = st.reading t) →
        Warranted right (Family Sup M₀ ⟨n, c', r'⟩) a) ↔
      Warranted right {m | m ∈ M₀ ∧ ∀ t, t ≠ e → Force Sup (fun _ => 0) t → m ∈ Cond st t} a := by
  classical
  constructor
  · rintro H m ⟨h0, hm⟩
    refine H (fun _ => 0) val st.content (fun t => if t = e then fun _ => univ else st.reading t)
      (fun _ _ => rfl) hc (fun t ht => by simp [ht]) m ⟨h0, fun t f c k => ?_⟩
    by_cases ht : t = e
    · simp [ht]
    · simpa [ht] using hm t ht f c k
  · rintro H n val' c' r' hv hc' hr m ⟨h0, hm⟩
    have := contents_same h hc hc' hv (.inl he)
    subst this
    refine H m ⟨h0, fun t ht f c k => ?_⟩
    have := hm t (force_mono Sup (fun _ p => absurd p (lt_irrefl 0)) f) c k
    simpa [hr t ht] using this

/-- Recomputing after a change stored at `e` is an overwrite. -/
theorem recompute_is_overwrite {Sup : E → Set (Set E)} (h : NoChain Sup)
    {stored : Set E} {val val' : E → Option C}
    {rule : ∀ t, ({u // Rests Sup t u} → Option C) → Option C} (st : State E C M) {c' : E → Option C}
    (hc : Coherent Sup stored val rule st.content) (hc' : Coherent Sup stored val' rule c')
    {e : E} (hv : ∀ t, t ≠ e → val t = val' t) :
    overwrite Sup e c' st = { st with content := c' } := by
  unfold overwrite
  congr 1
  funext t
  by_cases d : Down Sup e t
  · simp [d]
  · simp only [d, ite_false]
    exact contents_off_down h hc hc' hv d
#print axioms force_off_down
#print axioms force_mono
#print axioms retract_family
#print axioms retract_subset
#print axioms agree_all_iff
#print axioms leftover_iff
#print axioms disagree_example
#print axioms subset_iff_warrants
#print axioms outlasts_overwrite_iff
#print axioms contents_unique_exists
#print axioms contents_off_down
#print axioms contents_same
#print axioms outlasts_revision_computed_iff
#print axioms recompute_is_overwrite
end F3
