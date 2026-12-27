import Mathlib

namespace N1
open Relation

variable {X : Type*}

/-! ### 1. Places; an occupant is again a place; at most one occupant -/

abbrev State (X : Type*) := X → Option X

def empty : State X := fun _ => none
def Step (f : State X) (a b : X) : Prop := f a = some b
def Leads (f : State X) : X → X → Prop := ReflTransGen (Step f)
def OnCycle (f : State X) (c : X) : Prop := TransGen (Step f) c c
def Grows (f g : State X) : Prop := ∀ a b, f a = some b → g a = some b
/-- designated by an occupant, itself unoccupied -/
def Open (f : State X) (p : X) : Prop := f p = none ∧ ∃ q, f q = some p
/-- the vacancy met by starting at `q` and following occupants -/
def Asked (f : State X) (q p : X) : Prop := Leads f q p ∧ f p = none
def Fresh (f : State X) (p : X) : Prop := f p = none ∧ ∀ q, f q ≠ some p
def fill [DecidableEq X] (f : State X) (p o : X) : State X := Function.update f p (some o)

theorem asked_open {f : State X} {q p : X} (h : Asked f q p) (hq : f q ≠ none) : Open f p := by
  refine ⟨h.2, ?_⟩
  rcases ReflTransGen.cases_tail h.1 with e | ⟨c, _, hc⟩
  · exact absurd (e ▸ h.2) hq
  · exact ⟨c, hc⟩

/-! ### 2. Rival responses come from single occupancy -/

theorem vacancy_iff_fork [DecidableEq X] [Nontrivial X] (f : State X) (p : X) :
    f p = none ↔ ∃ g h : State X, Grows f g ∧ Grows f h ∧ (∀ x, x ≠ p → g x = h x) ∧
      ¬ ∃ k, Grows g k ∧ Grows h k := by
  constructor
  · intro hp
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have gr : ∀ o, Grows f (fill f p o) := by
      intro o x y hxy
      have : x ≠ p := by rintro rfl; simp [hp] at hxy
      simpa [fill, this] using hxy
    refine ⟨fill f p a, fill f p b, gr a, gr b, ?_, ?_⟩
    · intro x hx; simp [fill, hx]
    · rintro ⟨k, h1, h2⟩
      have e1 := h1 p a (by simp [fill])
      have e2 := h2 p b (by simp [fill])
      exact hab (Option.some.inj (e1.symm.trans e2))
  · rintro ⟨g, h, h1, h2, h3, h4⟩
    by_contra hp
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hp
    refine h4 ⟨g, fun _ _ e => e, fun a b e => ?_⟩
    by_cases ha : a = p
    · subst ha; rw [h1 _ _ ho, ← h2 _ _ ho, e]
    · rw [h3 a ha, e]

/-- With many occupants per place allowed, no two growths are ever rivals. -/
theorem no_rivals_without_single_occupancy (r s : X → X → Prop) :
    ∃ k : X → X → Prop, (∀ a b, r a b → k a b) ∧ (∀ a b, s a b → k a b) :=
  ⟨fun a b => r a b ∨ s a b, fun _ _ => Or.inl, fun _ _ => Or.inr⟩

/-! ### 3. Two ways a question goes away -/

theorem settled_or_lapsed {f g : State X} {p : X} (_ : Open f p) (hg : ¬ Open g p) :
    g p ≠ none ∨ ∀ q, f q = some p → g q ≠ some p := by
  by_cases h : g p = none
  · exact Or.inr fun q _ hq => hg ⟨h, q, hq⟩
  · exact Or.inl h

theorem growth_only_settles {f g : State X} {p : X} (hf : Open f p) (hfg : Grows f g)
    (hg : ¬ Open g p) : g p ≠ none := fun h =>
  hg ⟨h, hf.2.imp fun q hq => hfg q p hq⟩

/-! ### 4. What can be asked, under any definition that uses only the state -/

def act (σ : Equiv.Perm X) (f : State X) : State X := fun x => (f (σ.symm x)).map σ

/-- a rule selecting places from a state, using nothing but the state -/
def Uniform (Q : State X → Set X) : Prop := ∀ σ f x, σ x ∈ Q (act σ f) ↔ x ∈ Q f
/-- the same, for a rule that may also use a standpoint -/
def UniformFrom (Q : State X → X → Set X) : Prop :=
  ∀ σ f q x, σ x ∈ Q (act σ f) (σ q) ↔ x ∈ Q f q

theorem act_step (σ : Equiv.Perm X) (f : State X) (a b : X) :
    act σ f (σ a) = some (σ b) ↔ f a = some b := by
  simp [act]

theorem act_none (σ : Equiv.Perm X) (f : State X) (a : X) :
    act σ f (σ a) = none ↔ f a = none := by
  simp [act]

theorem open_uniform : Uniform (fun f : State X => {p | Open f p}) := by
  intro σ f x
  simp only [Set.mem_ofPred_eq, Open, act_none]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    exact ⟨σ.symm q, (act_step σ f _ _).1 (by simpa using hq)⟩
  · rintro ⟨q, hq⟩; exact ⟨σ q, (act_step σ f _ _).2 hq⟩

theorem act_swap_fresh [DecidableEq X] {f : State X} {a b : X} (ha : Fresh f a) (hb : Fresh f b) :
    act (Equiv.swap a b) f = f := by
  funext x
  have key : ∀ y, f x = some y → Equiv.swap a b y = y := fun y hy =>
    Equiv.swap_apply_of_ne_of_ne (fun e => ha.2 x (e ▸ hy)) (fun e => hb.2 x (e ▸ hy))
  by_cases hxa : x = a
  · subst hxa; simp [act, ha.1, hb.1]
  by_cases hxb : x = b
  · subst hxb; simp [act, ha.1, hb.1]
  simp only [act, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  cases h : f x with
  | none => rfl
  | some y => simp [key y h]

/-- No state-only rule separates two places the state has not touched. -/
theorem fresh_all_or_none {Q : State X → Set X} (hQ : Uniform Q) {f : State X} {a b : X}
    (ha : Fresh f a) (hb : Fresh f b) : a ∈ Q f ↔ b ∈ Q f := by
  classical
  have := hQ (Equiv.swap a b) f a
  rw [act_swap_fresh ha hb, Equiv.swap_apply_left] at this
  exact this.symm

theorem fresh_empty (p : X) : Fresh (empty : State X) p := ⟨rfl, fun _ h => by simp [empty] at h⟩

/-- Before any attribution there is only the indiscriminate question. -/
theorem before_attribution {Q : State X → Set X} (hQ : Uniform Q) :
    Q empty = ∅ ∨ Q empty = Set.univ := by
  by_cases h : ∃ a, a ∈ Q empty
  · obtain ⟨a, ha⟩ := h
    exact Or.inr (Set.eq_univ_of_forall fun b =>
      (fresh_all_or_none hQ (fresh_empty a) (fresh_empty b)).1 ha)
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun a ha => h ⟨a, ha⟩)

/-- A discriminating question needs an earlier attribution. -/
theorem discriminating_needs_attribution {Q : State X → Set X} (hQ : Uniform Q) {f : State X}
    (h1 : (Q f).Nonempty) (h2 : Q f ≠ Set.univ) : ∃ q p, f q = some p := by
  by_contra h
  push Not at h
  have : f = empty := by
    funext x
    cases e : f x with
    | none => rfl
    | some y => exact absurd e (h x y)
  subst this
  rcases before_attribution hQ with e | e
  · simp [e] at h1
  · exact h2 e

/-- A standpoint adds exactly one distinction: here / elsewhere. -/
theorem before_attribution_from {Q : State X → X → Set X} (hQ : UniformFrom Q) {q a b : X}
    (ha : a ≠ q) (hb : b ≠ q) : a ∈ Q empty q ↔ b ∈ Q empty q := by
  classical
  have := hQ (Equiv.swap a b) empty q a
  rw [act_swap_fresh (fresh_empty a) (fresh_empty b), Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm] at this
  exact this.symm

theorem act_leads (σ : Equiv.Perm X) {f : State X} {a b : X} (h : Leads f a b) :
    Leads (act σ f) (σ a) (σ b) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail ((act_step σ f _ _).2 s)

theorem act_inv (σ : Equiv.Perm X) (f : State X) : act σ⁻¹ (act σ f) = f := by
  funext x
  have : act σ f (σ x) = (f x).map σ := by simp [act]
  show (act σ f (σ x)).map _ = _
  rw [this]; cases f x <;> simp

theorem asked_uniform : UniformFrom (fun (f : State X) q => {p | Asked f q p}) := by
  intro σ f q x
  simp only [Set.mem_ofPred_eq, Asked, act_none]
  refine and_congr_left fun _ => ⟨fun h => ?_, act_leads σ⟩
  have := act_leads σ⁻¹ h
  rw [act_inv] at this
  simpa using this

/-- "What is here?": a specific question with no attribution at all, but with a standpoint. -/
theorem here_question (q p : X) : Asked (empty : State X) q p ↔ p = q := by
  constructor
  · rintro ⟨h, _⟩
    rcases ReflTransGen.cases_head h with e | ⟨c, hc, _⟩
    · exact e.symm
    · simp [Step, empty] at hc
  · rintro rfl; exact ⟨.refl, rfl⟩

/-- One attribution suffices for a specific question about somewhere else. -/
theorem one_attribution [DecidableEq X] {q p : X} (h : q ≠ p) (x : X) :
    Open (fill empty q p) x ↔ x = p := by
  constructor
  · rintro ⟨_, r, hr⟩
    by_cases e : r = q
    · subst e; simpa [fill, eq_comm] using hr
    · simp [fill, empty, e] at hr
  · rintro rfl; exact ⟨by simp [fill, empty, h.symm], q, by simp [fill]⟩

/-! ### 5. Pursuing a question -/

theorem dead {f : State X} {p x : X} (hp : f p = none) (h : Leads f p x) : x = p := by
  rcases ReflTransGen.cases_head h with e | ⟨c, hc, _⟩
  · exact e.symm
  · simp [Step, hp] at hc

theorem step_unique {f : State X} : Relator.RightUnique (Step f) :=
  fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)

theorem asked_unique {f : State X} {q p r : X} (hp : Asked f q p) (hr : Asked f q r) : p = r := by
  rcases ReflTransGen.total_of_right_unique step_unique hp.1 hr.1 with h | h
  · exact (dead hp.2 h).symm
  · exact dead hr.2 h

theorem cycle_persists {f : State X} {c x : X} (hc : OnCycle f c) (h : Leads f c x) :
    OnCycle f x := by
  induction h with
  | refl => exact hc
  | tail _ s ih =>
    obtain ⟨d, hd, hdx⟩ := TransGen.head'_iff.1 ih
    have := step_unique s hd
    subst this
    exact TransGen.tail' hdx s

theorem cycle_not_vacant {f : State X} {c : X} (hc : OnCycle f c) : f c ≠ none := by
  obtain ⟨d, hd, _⟩ := TransGen.head'_iff.1 hc
  simp [Step] at hd; simp [hd]

theorem not_asked_of_cycle {f : State X} {q c p : X} (h : Leads f q c) (hc : OnCycle f c) :
    ¬ Asked f q p := by
  intro hp
  rcases ReflTransGen.total_of_right_unique step_unique h hp.1 with k | k
  · exact cycle_not_vacant (cycle_persists hc k) hp.2
  · exact cycle_not_vacant (dead hp.2 k ▸ hc) hp.2

/-- In a finite state pursuit from any place ends at one vacancy or returns on itself. -/
theorem pursuit {f : State X} (hf : {x | f x ≠ none}.Finite) (q : X) :
    (∃! p, Asked f q p) ∨ ∃ c, Leads f q c ∧ OnCycle f c := by
  by_cases h : ∃ p, Asked f q p
  · obtain ⟨p, hp⟩ := h
    exact Or.inl ⟨p, hp, fun r hr => asked_unique hr hp⟩
  right
  have hocc : ∀ x, Leads f q x → f x ≠ none := fun x hx e => h ⟨x, hx, e⟩
  let nxt : X → X := fun x => (f x).getD x
  have hn : ∀ x, Leads f q x → Step f x (nxt x) := by
    intro x hx
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hocc x hx)
    simp [Step, nxt, hy]
  let s : ℕ → X := fun n => nxt^[n] q
  have hsucc : ∀ n, s (n+1) = nxt (s n) := fun n => Function.iterate_succ_apply' nxt n q
  have hs : ∀ n, Leads f q (s n) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih => rw [hsucc]; exact ih.tail (hn _ ih)
  have hlt : ∀ m k, TransGen (Step f) (s m) (s (m+k+1)) := by
    intro m k
    induction k with
    | zero => exact .single (by rw [Nat.add_zero, hsucc]; exact hn _ (hs m))
    | succ k ih => exact ih.tail (by rw [← Nat.add_assoc m k 1, hsucc (m+k+1)]; exact hn _ (hs _))
  have : ¬ Function.Injective s := by
    intro inj
    exact (Set.infinite_of_injective_forall_mem inj (fun n => hocc _ (hs n))) hf
  simp only [Function.Injective, not_forall] at this
  obtain ⟨m, n, e, hne⟩ := this
  rcases Nat.lt_or_gt_of_ne hne with l | l
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    exact ⟨s m, hs m, by have := hlt m k; rwa [← e] at this⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    exact ⟨s n, hs n, by have := hlt n k; rwa [e] at this⟩

/-- Finiteness is needed: an endless regress has neither vacancy nor cycle. -/
theorem regress : ∃ f : State ℕ, (∀ q p, ¬ Asked f q p) ∧ ∀ c, ¬ OnCycle f c := by
  refine ⟨fun n => some (n+1), fun q p h => by simpa using h.2, fun c h => ?_⟩
  have : ∀ a b, TransGen (Step fun n : ℕ => some (n+1)) a b → a < b := by
    intro a b h
    induction h with
    | single s => simp [Step] at s; omega
    | tail _ s ih => simp [Step] at s; omega
  exact lt_irrefl _ (this _ _ h)

/-! ### 6. Settling -/

/-- Responding with `o` hands the question on to whatever `o` itself leaves open. -/
theorem response_transfers [DecidableEq X] {f : State X} {q p : X} (h : Asked f q p) (o r : X) :
    Asked (fill f p o) q r ↔ Asked f o r ∧ r ≠ p := by
  have keep : ∀ a b, Step f a b → Step (fill f p o) a b := by
    intro a b s
    have : a ≠ p := by rintro rfl; simp [Step, h.2] at s
    simpa [Step, fill, this] using s
  have lift : ∀ {a b}, Leads f a b → Leads (fill f p o) a b := fun k => ReflTransGen.mono keep _ _ k
  have hpo : Step (fill f p o) p o := by simp [Step, fill]
  have hqo : Leads (fill f p o) q o := (lift h.1).tail hpo
  have vac : ∀ r, r ≠ p → ((fill f p o) r = none ↔ f r = none) := by
    intro r hr; simp [fill, hr]
  constructor
  · rintro ⟨h1, h2⟩
    have hr : r ≠ p := by rintro rfl; simp [fill] at h2
    have hop : ¬ Leads f o p := fun k =>
      not_asked_of_cycle hqo (TransGen.tail' (lift k) hpo) ⟨h1, h2⟩
    have hor : Leads (fill f p o) o r := by
      rcases ReflTransGen.total_of_right_unique step_unique hqo h1 with k | k
      · exact k
      · exact dead h2 k ▸ .refl
    refine ⟨⟨?_, (vac r hr).1 h2⟩, hr⟩
    clear h1 h2 hr
    induction hor with
    | refl => exact .refl
    | @tail b c _ s ih =>
      have : b ≠ p := by rintro rfl; exact hop ih
      exact ih.tail (by simpa [Step, fill, this] using s)
  · rintro ⟨h1, hr⟩
    exact ⟨hqo.trans (lift h1.1), (vac r hr).2 h1.2⟩

/-- When does a response end the pursuit? -/
theorem settles_iff [DecidableEq X] {f : State X} (hf : {x | f x ≠ none}.Finite) {q p : X}
    (h : Asked f q p) (o : X) :
    (∀ r, ¬ Asked (fill f p o) q r) ↔
      Leads f o p ∨ ∃ c, Leads f o c ∧ OnCycle f c := by
  simp only [response_transfers h]
  constructor
  · intro k
    rcases pursuit hf o with ⟨r, hr, _⟩ | c
    · have : r = p := by by_contra e; exact k r ⟨hr, e⟩
      exact Or.inl (this ▸ hr.1)
    · exact Or.inr c
  · rintro (k | ⟨c, hc, hcc⟩) r ⟨hr, hrp⟩
    · exact hrp (asked_unique hr ⟨k, h.2⟩)
    · exact not_asked_of_cycle hc hcc hr

/-- A question finally settled in a finite state is settled by going round. -/
theorem final_is_circular [DecidableEq X] {f : State X} (hf : {x | f x ≠ none}.Finite) {q p o : X}
    (k : ∀ r, ¬ Asked (fill f p o) q r) :
    ∃ c, Leads (fill f p o) q c ∧ OnCycle (fill f p o) c := by
  have fin : {x | fill f p o x ≠ none}.Finite := by
    refine (hf.insert p).subset fun x hx => ?_
    by_cases e : x = p
    · exact Or.inl e
    · right
      have hx' : fill f p o x ≠ none := hx
      simpa [fill, e] using hx'
  rcases pursuit fin q with ⟨r, hr, _⟩ | c
  · exact absurd hr (k r)
  · exact c

/-- Settling relative to a set `T` of places where asking stops. -/
theorem settles_to_stop [DecidableEq X] {f : State X} {q p : X} (h : Asked f q p) (o : X)
    (T : Set X) : (∃ r ∈ T, Asked (fill f p o) q r) ↔ ∃ r ∈ T, r ≠ p ∧ Asked f o r := by
  simp only [response_transfers h, and_comm]

/-- A response elsewhere leaves the question exactly where it was. -/
theorem elsewhere [DecidableEq X] {f : State X} {q p p' : X} (h : Asked f q p) (hne : p' ≠ p)
    (hp' : f p' = none) (o : X) : Asked (fill f p' o) q p := by
  refine ⟨ReflTransGen.mono (fun a b s => ?_) _ _ h.1, by simpa [fill, hne.symm] using h.2⟩
  have : a ≠ p' := by rintro rfl; simp [Step, hp'] at s
  simpa [Step, fill, this] using s

/-! ### 7. Stopping -/

/-- Something attributed, finitely much, nothing circular, and every open place in `T`. -/
def RestsOn (f : State X) (T : Set X) : Prop :=
  {x | f x ≠ none}.Finite ∧ (∃ q, f q ≠ none) ∧ (∀ c, ¬ OnCycle f c) ∧ ∀ p, Open f p → p ∈ T

/-- Non-circular finite rest requires, and only requires, one place where asking stops. -/
theorem rest_iff_stop [Nontrivial X] (T : Set X) :
    (∃ f : State X, RestsOn f T) ↔ T.Nonempty := by
  classical
  constructor
  · rintro ⟨f, hf, ⟨q, hq⟩, hc, hT⟩
    rcases pursuit hf q with ⟨p, hp, _⟩ | ⟨c, _, h⟩
    · exact ⟨p, hT p (asked_open hp hq)⟩
    · exact absurd h (hc c)
  · rintro ⟨t, ht⟩
    obtain ⟨q, hq⟩ := exists_ne t
    refine ⟨fill empty q t, (Set.finite_singleton q).subset ?_, ⟨q, by simp [fill]⟩, ?_, ?_⟩
    · intro x hx; by_contra e
      have e' : x ≠ q := e
      simp [fill, empty, e'] at hx
    · intro c hc
      have h1 : Leads (fill empty q t) q t := .single (by simp [Step, fill])
      have hcq : c = q := by
        by_contra e; exact cycle_not_vacant hc (by simp [fill, empty, e])
      subst hcq
      exact cycle_not_vacant (cycle_persists hc h1) (by simp [fill, empty, hq.symm])
    · intro p hp; exact ((one_attribution hq p).1 hp) ▸ ht

/-- A stopping rule drawn from the state alone cannot prefer one new response to another. -/
theorem stop_rule_blind [DecidableEq X] {T : State X → Set X} (hT : Uniform T) {f : State X}
    {p o o' : X} (hp : Open f p) (ho : Fresh f o) (ho' : Fresh f o') :
    o ∈ T (fill f p o) ↔ o' ∈ T (fill f p o') := by
  obtain ⟨q, hq⟩ := hp.2
  have h1 : p ≠ o := fun e => ho.2 q (e ▸ hq)
  have h2 : p ≠ o' := fun e => ho'.2 q (e ▸ hq)
  have key : act (Equiv.swap o o') (fill f p o) = fill f p o' := by
    funext x
    by_cases hx : x = p
    · subst hx; simp [act, fill, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have hx' : Equiv.swap o o' x ≠ p := by
        intro e
        apply hx
        have := congrArg (Equiv.swap o o') e
        simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using this
      have := congrFun (act_swap_fresh ho ho') x
      simp only [act, Equiv.symm_swap] at this
      simp [act, fill, hx, hx', this]
  have := hT (Equiv.swap o o') (fill f p o) o
  rw [key, Equiv.swap_apply_left] at this
  exact this.symm

/-! ### 8. Rival beginning: exclusion between moves, no attribution -/

/-- moves still in contention once `S` has been made -/
def Contested (ex : X → X → Prop) (S : Set X) : Set X :=
  {m | ∃ n, ex m n ∧ ∀ s ∈ S, ¬ ex s m ∧ ¬ ex s n}

/-- There a discriminating question precedes every move. -/
theorem rival_separates : ∃ ex : Fin 3 → Fin 3 → Prop, Symmetric ex ∧
    (Contested ex ∅).Nonempty ∧ Contested ex ∅ ≠ Set.univ := by
  refine ⟨fun a b => a ≠ b ∧ a ≠ 2 ∧ b ≠ 2, fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩,
    ⟨0, 1, by decide, by simp⟩, fun h => ?_⟩
  obtain ⟨n, hn, _⟩ : (2 : Fin 3) ∈ Contested _ ∅ := h ▸ Set.mem_univ _
  exact hn.2.1 rfl

/-- Exclusion is itself no more than differing occupants of a shared place. -/
theorem exclusion_from_places (ex : X → X → Prop) (hs : Symmetric ex) (hi : ∀ a, ¬ ex a a) :
    ∃ c : X → (Set X → Option X), ∀ a b,
      ex a b ↔ ∃ p x y, c a p = some x ∧ c b p = some y ∧ x ≠ y := by
  classical
  refine ⟨fun a s => if a ∈ s ∧ ∃ u v, ex u v ∧ s = {u, v} then some a else none, fun a b => ?_⟩
  constructor
  · intro h
    exact ⟨{a, b}, a, b, ite_eq_left ⟨by simp, a, b, h, rfl⟩, ite_eq_left ⟨by simp, a, b, h, rfl⟩,
      fun e => hi b (e ▸ h)⟩
  · rintro ⟨p, x, y, h1, h2, hxy⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h1 h2
    obtain ⟨⟨ha, u, v, huv, rfl⟩, rfl⟩ := h1
    obtain ⟨⟨hb, _⟩, rfl⟩ := h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · exact hs huv
    · exact absurd rfl hxy

end N1

open N1
#print axioms asked_open
#print axioms vacancy_iff_fork
#print axioms no_rivals_without_single_occupancy
#print axioms settled_or_lapsed
#print axioms growth_only_settles
#print axioms open_uniform
#print axioms asked_uniform
#print axioms fresh_all_or_none
#print axioms before_attribution
#print axioms discriminating_needs_attribution
#print axioms before_attribution_from
#print axioms here_question
#print axioms one_attribution
#print axioms pursuit
#print axioms regress
#print axioms response_transfers
#print axioms settles_iff
#print axioms final_is_circular
#print axioms settles_to_stop
#print axioms elsewhere
#print axioms rest_iff_stop
#print axioms stop_rule_blind
#print axioms rival_separates
#print axioms exclusion_from_places
