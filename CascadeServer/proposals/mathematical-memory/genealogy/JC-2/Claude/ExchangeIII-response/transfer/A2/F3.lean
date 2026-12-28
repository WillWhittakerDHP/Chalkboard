import Mathlib
open Set
namespace F3
variable {T M C : Type*}

def Rests (sup : T → Set (Set T)) (t u : T) : Prop := ∃ S ∈ sup t, u ∈ S
def Down (sup : T → Set (Set T)) (e t : T) : Prop :=
  Relation.ReflTransGen (fun a b => Rests sup b a) e t
/-- least set containing the asserted entries and closed under supports -/
inductive InForce (sup : T → Set (Set T)) (n : T → ℕ) : T → Prop
  | count {t} : 0 < n t → InForce sup n t
  | supp {t S} : S ∈ sup t → (∀ u ∈ S, InForce sup n u) → InForce sup n t
def cond (r : T → C → Set M) (c : T → Option C) (t : T) : Set M := {m | ∀ k, c t = some k → m ∈ r t k}
def family (M₀ : Set M) (sup : T → Set (Set T)) (n : T → ℕ) (c : T → Option C) (r : T → C → Set M) :
    Set M := {m | m ∈ M₀ ∧ ∀ t, InForce sup n t → m ∈ cond r c t}

theorem InForce.mono {sup : T → Set (Set T)} {n n' : T → ℕ} (h : ∀ t, 0 < n t → InForce sup n' t)
    {t : T} (ht : InForce sup n t) : InForce sup n' t := by
  induction ht with
  | count h' => exact h _ h'
  | supp hS _ ih => exact .supp hS ih

open Classical in
noncomputable def ow (sup : T → Set (Set T)) (e : T) (c new : T → Option C) : T → Option C :=
  fun t => if Down sup e t then new t else c t
open Classical in
noncomputable def zero (sup : T → Set (Set T)) (e : T) (n : T → ℕ) : T → ℕ :=
  fun t => if Down sup e t then 0 else n t

/-- old entries on the left, the separate new premises on the right -/
def sup2 (sup : T → Set (Set T)) : T ⊕ T → Set (Set (T ⊕ T))
  | .inl t => (fun S => Sum.inl '' S) '' sup t
  | .inr _ => ∅
open Classical in
noncomputable def n2 (sup : T → Set (Set T)) (e : T) (n : T → ℕ) : T ⊕ T → ℕ
  | .inl t => zero sup e n t
  | .inr t => if Down sup e t ∧ InForce sup n t then 1 else 0

noncomputable def OW (M₀ : Set M) (sup : T → Set (Set T)) (n : T → ℕ) (c : T → Option C)
    (r : T → C → Set M) (e : T) (new : T → Option C) : Set M := family M₀ sup n (ow sup e c new) r
noncomputable def RA (M₀ : Set M) (sup : T → Set (Set T)) (n : T → ℕ) (c : T → Option C)
    (r : T → C → Set M) (e : T) (new : T → Option C) : Set M :=
  family M₀ (sup2 sup) (n2 sup e n) (Sum.elim c new) (Sum.elim r r)

/-- downstream entries still in force when all downstream counts are zero -/
def Survives (sup : T → Set (Set T)) (n : T → ℕ) (e t : T) : Prop :=
  Down sup e t ∧ InForce sup (zero sup e n) t

theorem zero_le {sup : T → Set (Set T)} {n : T → ℕ} {e t : T} (h : InForce sup (zero sup e n) t) :
    InForce sup n t := h.mono fun t h => .count (by
      unfold zero at h; split_ifs at h with hd
      · exact absurd h (lt_irrefl _)
      · exact h)

theorem inForce_off {sup : T → Set (Set T)} {n : T → ℕ} {e t : T} (hd : ¬ Down sup e t) :
    InForce sup (zero sup e n) t ↔ InForce sup n t := by
  refine ⟨zero_le, fun h => ?_⟩
  induction h with
  | count h => exact .count (by simpa [zero, hd] using h)
  | @supp t S hS _ ih => exact .supp hS fun u hu => ih u hu fun h => hd (h.tail ⟨S, hS, hu⟩)

theorem inForce_inl {sup : T → Set (Set T)} {n : T → ℕ} {e : T} {t : T} :
    InForce (sup2 sup) (n2 sup e n) (.inl t) ↔ InForce sup (zero sup e n) t := by
  constructor
  · intro h
    generalize hx : (Sum.inl t : T ⊕ T) = x at h
    induction h generalizing t with
    | count h => subst hx; exact .count h
    | supp hS _ ih =>
      subst hx
      obtain ⟨S, hS, rfl⟩ := hS
      exact .supp hS fun u hu => ih _ ⟨u, hu, rfl⟩ rfl
  · intro h
    induction h with
    | count h => exact .count h
    | @supp t S hS _ ih =>
      refine .supp ⟨S, hS, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩; exact ih u hu

theorem inForce_inr {sup : T → Set (Set T)} {n : T → ℕ} {e : T} {t : T} :
    InForce (sup2 sup) (n2 sup e n) (.inr t) ↔ Down sup e t ∧ InForce sup n t := by
  classical
  constructor
  · rintro (h | ⟨hS, _⟩)
    · by_contra hc; simp [n2, hc] at h
    · exact absurd hS (by simp [sup2])
  · intro h; exact .count (by simp [n2, h])

/-- retract-and-add is overwriting plus the old conditions of the survivors -/
theorem mem_RA_iff {M₀ : Set M} {sup : T → Set (Set T)} {n : T → ℕ} {c : T → Option C}
    {r : T → C → Set M} {e : T} {new : T → Option C} {m : M} :
    m ∈ RA M₀ sup n c r e new ↔
      m ∈ OW M₀ sup n c r e new ∧ ∀ t, Survives sup n e t → m ∈ cond r c t := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, fun t ht => ?_⟩, fun t ht => h (.inl t) (inForce_inl.2 ht.2)⟩
    by_cases hd : Down sup e t
    · have := h (.inr t) (inForce_inr.2 ⟨hd, ht⟩)
      intro k hk; exact this k (by simpa [ow, hd] using hk)
    · have := h (.inl t) (inForce_inl.2 ((inForce_off hd).2 ht))
      intro k hk; exact this k (by simpa [ow, hd] using hk)
  · rintro ⟨⟨h0, h⟩, hs⟩
    refine ⟨h0, ?_⟩
    rintro (t | t) ht
    · rw [inForce_inl] at ht
      by_cases hd : Down sup e t
      · exact hs t ⟨hd, ht⟩
      · have := h t (zero_le ht)
        intro k hk; exact this k (by simpa [ow, hd] using hk)
    · rw [inForce_inr] at ht
      have := h t ht.2
      intro k hk; exact this k (by simpa [ow, ht.1] using hk)

theorem RA_eq_OW_iff {M₀ : Set M} {sup : T → Set (Set T)} {n : T → ℕ} {c : T → Option C}
    {r : T → C → Set M} {e : T} {new : T → Option C} :
    RA M₀ sup n c r e new = OW M₀ sup n c r e new ↔
      ∀ t, Survives sup n e t → OW M₀ sup n c r e new ⊆ cond r c t :=
  ⟨fun h _ ht _ hm => (mem_RA_iff.1 (h ▸ hm)).2 _ ht,
   fun h => Set.ext fun _ => ⟨fun hm => (mem_RA_iff.1 hm).1,
     fun hm => mem_RA_iff.2 ⟨hm, fun t ht => h t ht hm⟩⟩⟩

theorem always_eq_iff {M₀ : Set M} {sup : T → Set (Set T)} {n : T → ℕ} {c : T → Option C}
    {r : T → C → Set M} {e : T} :
    (∀ new, RA M₀ sup n c r e new = OW M₀ sup n c r e new) ↔
      ∀ t, Survives sup n e t → ∀ m ∈ M₀,
        (∀ u, ¬ Down sup e u → InForce sup n u → m ∈ cond r c u) → m ∈ cond r c t := by
  constructor
  · intro h t ht m m0 hm
    refine RA_eq_OW_iff.1 (h fun _ => none) t ht ⟨m0, fun u hu k hk => ?_⟩
    by_cases hd : Down sup e u
    · simp [ow, hd] at hk
    · exact hm u hd hu k (by simpa [ow, hd] using hk)
  · intro h new
    refine RA_eq_OW_iff.2 fun t ht m hm => h t ht m hm.1 fun u hd hu k hk =>
      hm.2 u hu k (by simpa [ow, hd] using hk)

theorem exists_survivor_iff {sup : T → Set (Set T)} {n : T → ℕ} {e : T} :
    (∃ t, Survives sup n e t) ↔
      ∃ t, Down sup e t ∧ ∃ S ∈ sup t, ∀ u ∈ S, ¬ Down sup e u ∧ InForce sup n u := by
  constructor
  · rintro ⟨t, hd, h⟩
    induction h with
    | count h => simp [zero, hd] at h
    | @supp t S hS hu ih =>
      by_cases hc : ∃ u ∈ S, Down sup e u
      · obtain ⟨u, hu, hd'⟩ := hc; exact ih u hu hd'
      · push Not at hc
        exact ⟨t, hd, S, hS, fun u h => ⟨hc u h, zero_le (hu u h)⟩⟩
  · rintro ⟨t, hd, S, hS, h⟩
    exact ⟨t, hd, .supp hS fun u hu => (inForce_off (h u hu).1).2 (h u hu).2⟩

/-- one entry, two situations -/
theorem smallest_difference :
    let sup : Unit → Set (Set Unit) := fun _ => {∅}
    let r : Unit → Bool → Set Bool := fun _ k => {k}
    OW univ sup (fun _ => 0) (fun _ => some true) r () (fun _ => some false) = {false} ∧
    RA univ sup (fun _ => 0) (fun _ => some true) r () (fun _ => some false) = ∅ := by
  intro sup r
  have hf : ∀ n, InForce sup n () := fun n => .supp (S := ∅) rfl (by simp)
  have hd : Down sup () () := .refl
  have h1 : OW univ sup (fun _ => 0) (fun _ => some true) r () (fun _ => some false) = {false} := by
    ext m
    constructor
    · intro h; exact h.2 () (hf _) false (by simp [ow, hd])
    · rintro rfl
      refine ⟨trivial, fun t _ k hk => ?_⟩
      have : k = false := by simpa [ow, show Down sup () t from hd] using hk.symm
      subst this; rfl
  refine ⟨h1, ?_⟩
  ext m
  rw [mem_RA_iff, h1]
  refine ⟨?_, fun h => h.elim⟩
  rintro ⟨rfl, h⟩
  exact absurd (h () ⟨hd, hf _⟩ true rfl) (by simp [r])

/-! counts and warrant -/
theorem family_anti {M₀ : Set M} {sup : T → Set (Set T)} {n n' : T → ℕ} (h : ∀ t, n t ≤ n' t)
    (c : T → Option C) (r : T → C → Set M) : family M₀ sup n' c r ⊆ family M₀ sup n c r :=
  fun _ hm => ⟨hm.1, fun t ht => hm.2 t (ht.mono fun _ h' => .count (h'.trans_le (h _)))⟩

/-- an answer is given by the situations where it is right -/
theorem all_warrants_kept_iff (F F' : Set M) : (∀ W : Set M, F ⊆ W → F' ⊆ W) ↔ F' ⊆ F :=
  ⟨fun h => h F subset_rfl, fun h _ hW => h.trans hW⟩

open Classical in
theorem withdraw_iff (sup : T → Set (Set T)) (n : T → ℕ) (e : T) :
    (∀ t, InForce sup (Function.update n e 0) t ↔ InForce sup n t) ↔
      (InForce sup n e → ∃ S ∈ sup e, ∀ u ∈ S, InForce sup (Function.update n e 0) u) := by
  constructor
  · intro h he
    rcases (h e).2 he with h' | ⟨hS, hu⟩
    · simp at h'
    · exact ⟨_, hS, hu⟩
  · intro h t
    constructor
    · refine InForce.mono fun u hu => .count ?_
      by_cases hue : u = e
      · subst hue; simp at hu
      · simpa [hue] using hu
    · refine InForce.mono fun u hu => ?_
      by_cases hue : u = e
      · subst hue
        obtain ⟨S, hS, h'⟩ := h (.count hu)
        exact .supp hS h'
      · exact .count (by simpa [hue] using hu)

/-! stored and computed contents -/
def Local (sup : T → Set (Set T)) (rule : T → (T → Option C) → Option C) : Prop :=
  ∀ t c c', (∀ u, Rests sup t u → c u = c' u) → rule t c = rule t c'
/-- `c` has the stored contents `st` and obeys the rules at the computed entries -/
def Good (comp : T → Prop) (rule : T → (T → Option C) → Option C) (st c : T → Option C) : Prop :=
  ∀ t, (comp t → c t = rule t c) ∧ (¬ comp t → c t = st t)

/-- `t` is `e`, or is reached from `e` through computed entries only -/
def Reach (sup : T → Set (Set T)) (comp : T → Prop) (e t : T) : Prop :=
  Relation.ReflTransGen (fun a b => Rests sup b a ∧ comp b) e t

theorem unreached_same {sup : T → Set (Set T)} (wf : WellFounded fun u t => Rests sup t u)
    {comp : T → Prop} {rule : T → (T → Option C) → Option C} (hl : Local sup rule)
    {st st' c c' : T → Option C} {e : T} (he : ∀ t, t ≠ e → st t = st' t)
    (hc : Good comp rule st c) (hc' : Good comp rule st' c') :
    ∀ t, (¬ Reach sup comp e t ∨ comp e) → c t = c' t := by
  intro t
  induction t using wf.induction with
  | _ t ih =>
    intro ht
    by_cases h : comp t
    · rw [(hc t).1 h, (hc' t).1 h]
      refine hl t _ _ fun u hu => ih u hu (ht.imp_left fun h' r => h' (r.tail ⟨hu, h⟩))
    · rw [(hc t).2 h, (hc' t).2 h]
      refine he t ?_
      rintro rfl
      exact ht.elim (fun h' => h' .refl) h

theorem existsUnique_good {sup : T → Set (Set T)} (wf : WellFounded fun u t => Rests sup t u)
    {comp : T → Prop} {rule : T → (T → Option C) → Option C} (hl : Local sup rule)
    (st : T → Option C) : ∃! c, Good comp rule st c := by
  classical
  let F : (t : T) → ((u : T) → Rests sup t u → Option C) → Option C := fun t f =>
    if comp t then rule t (fun u => if h : Rests sup t u then f u h else none) else st t
  have hF : ∀ t, wf.fix F t = F t fun u _ => wf.fix F u := fun t => wf.fix_eq F t
  refine ⟨wf.fix F, fun t => ⟨fun h => ?_, fun h => ?_⟩, fun c hc => ?_⟩
  · conv_lhs => rw [hF]
    simp only [F, h, ite_true]
    exact hl t _ _ fun u hu => by simp only [hu, dite_true]
  · rw [hF]; simp [F, h]
  · funext t
    induction t using wf.induction with
    | _ t ih =>
      rw [hF]
      by_cases h : comp t
      · rw [(hc t).1 h]; simp only [F, h, ite_true]
        exact hl t _ _ fun u hu => by simp only [hu, dite_true]; exact ih u hu
      · rw [(hc t).2 h]; simp [F, h]

/-- some rules and stored contents make a stored revision at `e` change `t`, iff `t` is reached -/
theorem can_change_iff [Nonempty C] {sup : T → Set (Set T)}
    (wf : WellFounded fun u t => Rests sup t u) (comp : T → Prop) (e t : T) :
    (∃ (rule : T → (T → Option C) → Option C) (st st' c c' : T → Option C), Local sup rule ∧
      (∀ u, u ≠ e → st u = st' u) ∧ Good comp rule st c ∧ Good comp rule st' c' ∧ c t ≠ c' t) ↔
      ¬ comp e ∧ Reach sup comp e t := by
  classical
  constructor
  · rintro ⟨rule, st, st', c, c', hl, he, hc, hc', hne⟩
    by_contra hn
    refine hne (unreached_same wf hl he hc hc' t ?_)
    tauto
  · rintro ⟨he, hr⟩
    obtain ⟨k⟩ := ‹Nonempty C›
    let rule : T → (T → Option C) → Option C := fun t c =>
      if ∃ u, Rests sup t u ∧ c u ≠ none then some k else none
    have hl : Local sup rule := by
      intro t c c' h
      have : (∃ u, Rests sup t u ∧ c u ≠ none) ↔ ∃ u, Rests sup t u ∧ c' u ≠ none :=
        exists_congr fun u => and_congr_right fun hu => by rw [h u hu]
      simp only [rule, this]
    let st' : T → Option C := fun u => if u = e then some k else none
    obtain ⟨c', hc', _⟩ := existsUnique_good (comp := comp) wf hl st'
    refine ⟨rule, fun _ => none, st', fun _ => none, c', hl, fun u hu => by simp [st', hu],
      fun u => ⟨fun _ => by simp [rule], fun _ => rfl⟩, hc', ?_⟩
    have : c' t ≠ none := by
      induction hr with
      | refl => rw [(hc' e).2 he]; simp [st']
      | tail _ h ih =>
        rw [(hc' _).1 h.2]
        have : ∃ u, Rests sup _ u ∧ c' u ≠ none := ⟨_, h.1, ih⟩
        simp [rule, this]
    exact fun h => this h.symm

/-- the revised contents are an overwriting of the old ones downstream of `e` -/
theorem revise_eq_ow {sup : T → Set (Set T)} (wf : WellFounded fun u t => Rests sup t u)
    {comp : T → Prop} {rule : T → (T → Option C) → Option C} (hl : Local sup rule)
    {st st' c c' : T → Option C} {e : T} (he : ∀ t, t ≠ e → st t = st' t)
    (hc : Good comp rule st c) (hc' : Good comp rule st' c') : c' = ow sup e c c' := by
  funext t
  by_cases hd : Down sup e t
  · simp [ow, hd]
  · simp only [ow, hd, ite_false]
    refine (unreached_same wf hl he hc hc' t (.inl fun r => hd ?_)).symm
    exact Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ r

open Classical in
theorem revise_comm {sup : T → Set (Set T)} (wf : WellFounded fun u t => Rests sup t u)
    {comp : T → Prop} {rule : T → (T → Option C) → Option C} (hl : Local sup rule)
    {st c c' : T → Option C} {e e' : T} (hne : e ≠ e') (x x' : Option C)
    (hc : Good comp rule (Function.update (Function.update st e x) e' x') c)
    (hc' : Good comp rule (Function.update (Function.update st e' x') e x) c') : c = c' := by
  rw [Function.update_comm hne] at hc
  exact (existsUnique_good wf hl _).unique hc hc'

/-- narrowing the condition of a stored entry can lose a warranted answer:
`false` is stored, `true` is computed from it -/
theorem narrowing_loses :
    let sup : Bool → Set (Set Bool) := fun t => if t then {{false}} else ∅
    let r : Bool → Bool → Set Bool := fun _ k => {k}
    let rule : Bool → (Bool → Option Bool) → Option Bool :=
      fun t c => if t = true ∧ c false = none then some true else none
    ∃ c c' : Bool → Option Bool, Local sup rule ∧
      Good (· = true) rule (fun _ => none) c ∧ Good (· = true) rule (fun _ => some false) c' ∧
      cond r c' false ⊂ cond r c false ∧
      family univ sup (fun _ => 1) c r = {true} ∧ family univ sup (fun _ => 1) c' r = {false} := by
  intro sup r rule
  refine ⟨fun t => if t then some true else none, fun t => if t then none else some false,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) c c' h
    · simp [rule]
    · simp [rule, h false ⟨{false}, by simp [sup], rfl⟩]
  · rintro (_ | _) <;> simp [rule]
  · rintro (_ | _) <;> simp [rule]
  · refine ⟨fun m _ k hk => by simp at hk, fun h => ?_⟩
    have := h (show true ∈ _ from fun k hk => by simp at hk) false (by simp)
    simp [r] at this
  · ext m
    constructor
    · intro h; exact h.2 true (.count one_pos) true (by simp)
    · rintro rfl; refine ⟨trivial, ?_⟩
      rintro (_ | _) _ k hk
      · simp at hk
      · obtain rfl : true = k := by simpa using hk
        rfl
  · ext m
    constructor
    · intro h; exact h.2 false (.count one_pos) false (by simp)
    · rintro rfl; refine ⟨trivial, ?_⟩
      rintro (_ | _) _ k hk
      · obtain rfl : false = k := by simpa using hk
        rfl
      · simp at hk

#print axioms mem_RA_iff
#print axioms RA_eq_OW_iff
#print axioms always_eq_iff
#print axioms exists_survivor_iff
#print axioms smallest_difference
#print axioms family_anti
#print axioms all_warrants_kept_iff
#print axioms withdraw_iff
#print axioms existsUnique_good
#print axioms unreached_same
#print axioms can_change_iff
#print axioms revise_eq_ow
#print axioms revise_comm
#print axioms narrowing_loses
end F3
