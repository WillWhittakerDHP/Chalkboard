import Main
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
/-! Recovering Cascade: issues, the single-valued case, reports, tests, strategies. -/
set_option autoImplicit false
namespace Y1
open Classical _root_.Inquiry.Resolution
open _root_.Cascade.Inquiry.DisturbingTests

/-! ## 1. Issues -/
section Issues
/-- Standings on given situations: nonempty sets of them. -/
abbrev NE (W : Type) := {s : Set W // s.Nonempty}
def asks {W : Type} {E : Type*} (d : NE W → E) : Issue W := {s | ∀ h : s.Nonempty, Settled d ⟨s, h⟩}

variable {W : Type}
theorem min_iff (c : NE W) : IsMin c ↔ ∃ w, c.1 = {w} := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := c.2
    have : c ≤ ⟨{w}, w, rfl⟩ := h (b := ⟨{w}, w, rfl⟩) (Set.singleton_subset_iff.2 hw)
    exact ⟨w, Set.Subset.antisymm this (Set.singleton_subset_iff.2 hw)⟩
  · rintro ⟨w, hw⟩ b hb
    obtain ⟨v, hv⟩ := b.2
    have e : v = w := by have := hb hv; rwa [hw] at this
    intro x hx
    rw [hw] at hx
    rw [Set.mem_singleton_iff.1 hx, ← e]; exact hv

/-- RECOVERED: the issues are what two-valued deeds ask. -/
theorem isIssue_iff_asks (I : Issue W) : IsIssue I ↔ ∃ d : NE W → Bool, I = asks d := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := (question_range {c : NE W | c.1 ∈ I}).2
      ⟨fun a b hba ha => h.down _ _ hba ha, fun c hc => by
        obtain ⟨w, hw⟩ := (min_iff c).1 hc
        exact (hw ▸ h.cover w : c.1 ∈ I)⟩
    refine ⟨d, Set.ext fun s => ⟨fun hs hn => (hd ⟨s, hn⟩).1 hs, fun hs => ?_⟩⟩
    rcases s.eq_empty_or_nonempty with rfl | hn
    exacts [h.empty_mem, (hd ⟨s, hn⟩).2 (hs hn)]
  · rintro ⟨d, rfl⟩
    exact ⟨fun h => absurd h Set.not_nonempty_empty,
      fun s t hts hs hn => settled_down (hs (hn.mono hts)) hts,
      fun w hn => settled_min d ((min_iff _).2 ⟨w, rfl⟩)⟩

/-- On derived situations (complete standings of `P`), what a deed asks. -/
def ext {P : Type} [PartialOrder P] (c : P) : Set {w : P // IsMin w} := {w | w.1 ≤ c}
def induced {P : Type} [PartialOrder P] {E : Type*} (d : P → E) : Issue {w : P // IsMin w} :=
  {s | ∃ c, Settled d c ∧ s ⊆ ext c}

/-- RECOVERED without given situations: the issues obtained are those whose members lie in an expressible member. -/
theorem induced_iff {P : Type} [PartialOrder P] [Nonempty P] (I : Issue {w : P // IsMin w})
    (sit : ∀ c : P, ∃ w ≤ c, IsMin w) :
    (∃ d : P → Bool, (∀ c, ext c ∈ I ↔ Settled d c) ∧ I = induced d) ↔
      IsIssue I ∧ ∀ s ∈ I, ∃ c, s ⊆ ext c ∧ ext c ∈ I := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨⟨?_, fun s t hts ⟨c, hc, hs⟩ => ⟨c, hc, hts.trans hs⟩, fun w =>
      ⟨w.1, settled_min d w.2, Set.singleton_subset_iff.2 (le_refl w.1)⟩⟩, fun s ⟨c, hc, hs⟩ => ⟨c, hs, (hd c).2 hc⟩⟩
    obtain ⟨c⟩ := ‹Nonempty P›
    obtain ⟨w, _, hw⟩ := sit c
    exact ⟨w, settled_min d hw, Set.empty_subset _⟩
  · rintro ⟨hI, hx⟩
    obtain ⟨d, hd⟩ := (question_range {c : P | ext c ∈ I}).2
      ⟨fun a b hba ha => hI.down _ _ (fun w hw => le_trans (show w.1 ≤ b from hw) hba) ha, fun c hc => by
        have : ext c = {(⟨c, hc⟩ : {w : P // IsMin w})} := Set.ext fun w =>
          ⟨fun hw => Subtype.ext (le_antisymm hw (hc hw)), fun hw => by rw [hw]; exact le_refl c⟩
        exact (this ▸ hI.cover _ : ext c ∈ I)⟩
    refine ⟨d, hd, Set.ext fun s => ⟨fun hs => ?_, fun ⟨c, hc, hs⟩ => hI.down _ _ hs ((hd c).2 hc)⟩⟩
    obtain ⟨c, hs, hc⟩ := hx s hs
    exact ⟨c, (hd c).1 hc, hs⟩

/-! ## 2. Acceptable answers -/

/-- Act only when every remaining situation agrees. -/
noncomputable def planOf {A : Type} (q : W → A) (c : NE W) : Option A :=
  if ∀ w ∈ c.1, q w = q c.2.some then some (q c.2.some) else none

theorem planOf_settled {A : Type} (q : W → A) (c : NE W) : Settled (planOf q) c ↔ c.1 ∈ partIssue q := by
  have one : ∀ (y : NE W) (a : A), (∀ w ∈ y.1, q w = a) → planOf q y = some a := fun y a h => by
    have e := h _ y.2.some_mem
    unfold planOf; rw [ite_eq_left (fun w hw => (h w hw).trans e.symm), e]
  constructor
  · intro h
    have s : ∀ w ∈ c.1, planOf q c = some (q w) := fun w hw =>
      (h ⟨{w}, w, rfl⟩ (Set.singleton_subset_iff.2 hw)).symm.trans (one _ _ fun v hv => by rw [hv])
    exact ⟨q c.2.some, fun w hw => Option.some.inj ((s w hw).symm.trans (s _ c.2.some_mem))⟩
  · rintro ⟨a, ha⟩ y hy
    rw [one c a ha, one y a fun w hw => ha w (hy hw)]

/-- RECOVERED: an issue is single-valued iff some deed asking it is fixed at a standing as soon as its complete extensions agree. -/
theorem single_valued_iff {I : Issue W} (hI : IsIssue I) :
    (∃ (A : Type) (q : W → A), I = partIssue q) ↔ ∃ (E : Type) (d : NE W → E), I = asks d ∧
      ∀ c : NE W, (∀ v ∈ c.1, ∀ w ∈ c.1, d ⟨{v}, v, rfl⟩ = d ⟨{w}, w, rfl⟩) → Settled d c := by
  constructor
  · rintro ⟨A, q, rfl⟩
    refine ⟨Option A, planOf q, Set.ext fun s => ⟨fun h hn => (planOf_settled q ⟨s, hn⟩).2 h, fun h => ?_⟩, fun c h => ?_⟩
    · rcases s.eq_empty_or_nonempty with rfl | hn
      exacts [hI.empty_mem, (planOf_settled q ⟨s, hn⟩).1 (h hn)]
    · refine (planOf_settled q c).2 ⟨q c.2.some, fun w hw => ?_⟩
      have o : ∀ v, planOf q ⟨{v}, v, rfl⟩ = some (q v) := fun v => by
        have e : (Set.singleton_nonempty v).some = v := (Set.singleton_nonempty v).some_mem
        unfold planOf
        exact (ite_eq_left (fun w hw => by rw [Set.mem_singleton_iff.1 hw]; exact congrArg q e.symm)).trans (congrArg (some ∘ q) e)
      have := h w hw _ c.2.some_mem
      rw [o, o] at this; exact Option.some.inj this
  · rintro ⟨E, d, rfl, h⟩
    refine ⟨Option E, fun w => some (d ⟨{w}, w, rfl⟩), Set.ext fun s => ⟨fun hs => ?_, ?_⟩⟩
    · rcases s.eq_empty_or_nonempty with rfl | hn
      · exact ⟨none, fun _ h => h.elim⟩
      · exact ⟨some (d ⟨s, hn⟩), fun w hw => congrArg some (hs hn ⟨{w}, w, rfl⟩ (Set.singleton_subset_iff.2 hw))⟩
    · rintro ⟨a, ha⟩ hn
      exact h ⟨s, hn⟩ fun v hv w hw => Option.some.inj ((ha v hv).trans (ha w hw).symm)

/-- Several acceptable answers: indifference, case by case, between single-valued questions. -/
theorem mentionSome_iff_selection {A : Type} {R : W → A → Prop} (hR : ∀ w, ∃ a, R w a) (s : Set W) :
    s ∈ mentionSome R ↔ ∃ q : W → A, (∀ w, R w (q w)) ∧ s ∈ partIssue q := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun w => if w ∈ s then a else (hR w).choose, fun w => ?_, a, fun w hw => by simp [hw]⟩
    by_cases h : w ∈ s
    · simpa [h] using ha w h
    · simpa [h] using (hR w).choose_spec
  · rintro ⟨q, hq, a, ha⟩; exact ⟨a, fun w hw => ha w hw ▸ hq w⟩

/-- Indifference between whole plans is weaker: `id` and `not` are never both constant, yet case by case anything goes. -/
theorem plans_not_cases : (Set.univ : Set Bool) ∈ mentionSome (fun w a => a = w ∨ a = !w) ∧
    (Set.univ : Set Bool) ∉ partIssue (id : Bool → Bool) ∧ (Set.univ : Set Bool) ∉ partIssue (not : Bool → Bool) := by
  refine ⟨⟨true, by decide⟩, ?_, ?_⟩ <;> rintro ⟨a, ha⟩ <;>
    · have := (ha true trivial).trans (ha false trivial).symm; simp at this

/-- MAIN 5a. A question does not determine which answers are right: `q` and its opposite are one question. -/
theorem question_blind_to_acceptability [Nonempty W] :
    ¬ ∃ F : Issue W → W → Bool → Prop, ∀ q : W → Bool, F (partIssue q) = fun w a => q w = a := by
  rintro ⟨F, h⟩
  have e : partIssue (fun _ : W => true) = partIssue (fun _ : W => false) :=
    Set.ext fun s => ⟨fun _ => ⟨false, fun _ _ => rfl⟩, fun _ => ⟨true, fun _ _ => rfl⟩⟩
  have := congrFun (congrFun ((h _).symm.trans ((congrArg F e).trans (h _))) (Classical.arbitrary W)) true
  simp at this

/-- MAIN 5b. Nor does the whole beginning (order, situations, plan): no rule blind to the names of deeds
is met by exactly one of two unconditional plans, so none agrees with an outside standard `q`. -/
theorem no_rule_for_acceptability {P E : Type*} (Acc : (P → E) → P → E → Prop)
    (u : ∀ (π : Equiv.Perm E) d c e, Acc (π ∘ d) c (π e) ↔ Acc d c e) :
    (∀ c e e', Acc (fun _ => e) c e ↔ Acc (fun _ => e') c e') ∧
      ∀ q : P → E, Nontrivial E → Nonempty P → ¬ ∀ d c, Acc d c (d c) ↔ d c = q c := by
  have k : ∀ c e e', Acc (fun _ => e) c e ↔ Acc (fun _ => e') c e' := fun c e e' => by
    have := u (Equiv.swap e e') (fun _ => e) c e
    rw [Equiv.swap_apply_left] at this
    rw [← this]
    exact iff_of_eq (congrArg (fun d => Acc d c e') (funext fun _ => Equiv.swap_apply_left e e'))
  refine ⟨k, fun q _ ⟨c⟩ h => ?_⟩
  obtain ⟨e, he⟩ := exists_ne (q c)
  exact he ((h (fun _ => e) c).1 ((k c (q c) e).1 ((h (fun _ => q c) c).2 rfl)))

/-! ## 3. What needs something singled out first -/

/-- "Which?" is the same under every renaming of situations and is open from the start. -/
theorem which_is_uniform : (∀ (σ : Equiv.Perm W) (s : Set W), σ '' s ∈ partIssue (id : W → W) ↔ s ∈ partIssue (id : W → W)) ∧
    (Nontrivial W → Set.univ ∉ partIssue (id : W → W)) := by
  refine ⟨fun σ s => ⟨?_, ?_⟩, fun _ ⟨a, ha⟩ => ?_⟩
  · rintro ⟨a, ha⟩; exact ⟨σ.symm a, fun w hw => σ.injective (by simpa using ha _ ⟨w, hw, rfl⟩)⟩
  · rintro ⟨a, ha⟩; exact ⟨σ a, by rintro _ ⟨w, hw, rfl⟩; exact congrArg σ (ha w hw)⟩
  · obtain ⟨b, hb⟩ := exists_ne a; exact hb (ha b trivial)

/-- "Whether `p`" is not, given three situations: something must single `p` out. -/
theorem whether_not_uniform {p : Set W} {a b c : W} (hab : a ≠ b) (ha : a ∈ p) (hb : b ∈ p) (hc : c ∉ p) :
    ¬ ∀ (σ : Equiv.Perm W) (s : Set W), σ '' s ∈ polar p ↔ s ∈ polar p := by
  intro h
  have h1 : ({a, b} : Set W) ∈ polar p := .inl (by rintro x (rfl | rfl) <;> assumption)
  have h2 := (h (Equiv.swap b c) _).2 h1
  have ac : a ≠ c := by rintro rfl; exact hc ha
  rw [Set.image_pair, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab ac] at h2
  rcases h2 with h2 | h2
  · exact hc (h2 (by simp))
  · exact h2 (show a ∈ ({a, c} : Set W) by simp) ha
end Issues

/-! ## 4. Reports -/
section Reports
variable {W A : Type}
/-- A report assigns to each situation the content said there; truthful: `w ∈ r w`. -/
theorem content_resolves {r : W → Set W} (tr : ∀ w, w ∈ r w) {q : W → A}
    (h : ∀ w, r w ∈ partIssue q) : Cascade.Observation.Resolves Set.univ r q := by
  intro m _ m' _ e
  obtain ⟨a, ha⟩ := h m
  exact (ha m (tr m)).trans (ha m' (e ▸ tr m')).symm

/-- That it was said may settle what its content does not. -/
theorem occurrence_exceeds_content : ∃ r : Bool → Set Bool, (∀ w, w ∈ r w) ∧
    Cascade.Observation.Resolves Set.univ r id ∧ ¬ ∀ w, r w ∈ partIssue (id : Bool → Bool) := by
  refine ⟨fun w => if w then Set.univ else {false}, by simp, ?_, fun h => ?_⟩
  · intro m _ m' _ e
    have x := congrArg (true ∈ ·) e
    cases m <;> cases m' <;> simp at x ⊢
  · obtain ⟨a, ha⟩ := h true
    have := (ha true (by simp)).trans (ha false (by simp)).symm; simp at this

/-- RECOVERED: resolution by an observation is a report whose content is its own occurrence, settling what `planOf q` asks. -/
theorem resolves_iff_reports {O : Type} (Γ : Set W) (obs : W → O) (q : W → A) :
    Cascade.Observation.Resolves Γ obs q ↔ ∀ (m : W) (hm : m ∈ Γ),
      Settled (planOf q) ⟨{x | x ∈ Γ ∧ obs x = obs m}, m, hm, rfl⟩ := by
  simp only [planOf_settled]
  exact ⟨fun h m hm => ⟨q m, fun x hx => h x hx.1 m hm hx.2⟩, fun h m hm m' hm' e => by
    obtain ⟨a, ha⟩ := h m' hm'
    exact (ha m ⟨hm, e⟩).trans (ha m' ⟨hm', rfl⟩).symm⟩

/-- For truthful reports: content and occurrence settle the same questions iff each content implies its occurrence. -/
theorem report_exact_iff {r : W → Set W} (tr : ∀ w, w ∈ r w) :
    (∀ w, ∀ v ∈ r w, r v = r w) ↔
      ∀ (B : Type) (q : W → B), (∀ w, r w ∈ partIssue q) ↔ Cascade.Observation.Resolves Set.univ r q := by
  constructor
  · exact fun h B q => ⟨content_resolves tr, fun k w => ⟨q w, fun v hv => k v trivial w trivial (h w v hv)⟩⟩
  · intro h w v hv
    obtain ⟨a, ha⟩ := (h _ r).2 (Cascade.Observation.resolves_self r) w
    exact (ha v hv).trans (ha w (tr w)).symm
end Reports

/-! ## 5. Tests that change their subject -/
section Tests
variable {X E Y Z : Type*} (M : AdaptivePlans.Model X E Y)
/-- The standing on the present state after reading `y` in test `e`. -/
def after (e : E) (y : Y) (c : Set X) : Set X := M.effect e '' {x | x ∈ c ∧ M.read e x = y}

/-- A test is an assertion iff it leaves alone every state giving that reading. -/
theorem test_is_assertion_iff (e : E) (y : Y) :
    (∃ a, ∀ c, after M e y c = c ∩ a) ↔ ∀ x, M.read e x = y → M.effect e x = x := by
  constructor
  · rintro ⟨a, h⟩ x hx
    have : M.effect e x ∈ ({x} : Set X) ∩ a := h {x} ▸ ⟨x, ⟨rfl, hx⟩, rfl⟩
    exact this.1
  · intro h
    refine ⟨{x | M.read e x = y}, fun c => Set.ext fun x => ⟨?_, fun hx => ⟨x, hx, h x hx.2⟩⟩⟩
    rintro ⟨x, hx, rfl⟩; rw [h x hx.2]; exact hx

/-- What assertions never do: a test can reopen a settled question, exactly when it sends alike states apart. -/
theorem test_keeps_iff {A : Type*} (q : X → A) (e : E) (y : Y) :
    (∀ c, (∀ u ∈ c, ∀ v ∈ c, q u = q v) → ∀ u ∈ after M e y c, ∀ v ∈ after M e y c, q u = q v) ↔
      ∀ u v, M.read e u = y → M.read e v = y → q u = q v → q (M.effect e u) = q (M.effect e v) := by
  constructor
  · intro h u v hu hv e'
    exact h {u, v} (by rintro a (rfl | rfl) b (rfl | rfl) <;> simp [e']) _ ⟨u, ⟨by simp, hu⟩, rfl⟩ _ ⟨v, ⟨by simp, hv⟩, rfl⟩
  · rintro h c hc _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact h u v hu.2 hv.2 (hc u hu.1 v hv.1)

/-! ## 6. Strategies: plans whose deeds are tests -/

/-- Standings on the original answer and the present state. -/
def upd (e : E) (y : Y) (S : Set (Z × X)) : Set (Z × X) :=
  {p | ∃ x, (p.1, x) ∈ S ∧ M.read e x = y ∧ M.effect e x = p.2}
def Known (S : Set (Z × X)) : Prop := ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1
def start (F : X → Prop) (q : X → Z) : Set (Z × X) := {p | F p.2 ∧ q p.2 = p.1}

/-- Following a plan on standings ends with the original answer known. -/
inductive Ends (p : Set (Z × X) → Option E) : Set (Z × X) → Prop
  | stop {S} : p S = none → Known S → Ends p S
  | go {S e} : p S = some e → (∀ y, Ends p (upd M e y S)) → Ends p S

def Wins : AdaptivePlans.Tree E Y → Set (Z × X) → Prop
  | .done _, S => Known S
  | .ask e k, S => ∀ y, Wins (k y) (upd M e y S)

def pairs (S : Set (Z × X)) : AdaptivePlans.Pairs X := fun u v => ∃ z z', (z, u) ∈ S ∧ (z', v) ∈ S ∧ z ≠ z'

theorem wins_iff (t : AdaptivePlans.Tree E Y) (S : Set (Z × X)) :
    Wins M t S ↔ AdaptivePlans.separates (pairs S) (M.run t) := by
  induction t generalizing S with
  | done =>
    constructor
    · rintro h u v ⟨z, z', h1, h2, ne⟩ _; exact ne (h _ h1 _ h2)
    · intro h a ha b hb; by_contra ne; exact h a.2 b.2 ⟨a.1, b.1, ha, hb, ne⟩ rfl
  | ask e k ih =>
    rw [M.ask_iff]
    refine forall_congr' fun y => (ih y _).trans (iff_of_eq (congrArg (fun D => AdaptivePlans.separates D _) ?_))
    funext u v
    refine propext ⟨?_, ?_⟩
    · rintro ⟨z, z', ⟨x, h1, h2, h3⟩, ⟨x', h1', h2', h3'⟩, ne⟩
      exact ⟨x, x', ⟨z, z', h1, h1', ne⟩, h2, h2', h3, h3'⟩
    · rintro ⟨x, x', ⟨z, z', h1, h1', ne⟩, h2, h2', h3, h3'⟩
      exact ⟨z, z', ⟨x, h1, h2, h3⟩, ⟨x', h1', h2', h3'⟩, ne⟩

/-- One plan on standings wins wherever any strategy with memory of its transcript does. -/
theorem one_plan : ∃ p : Set (Z × X) → Option E, ∀ S, (∃ t : AdaptivePlans.Tree E Y, Wins M t S) ↔ Ends M p S := by
  let sub : AdaptivePlans.Tree E Y → AdaptivePlans.Tree E Y → Prop := fun a b => ∃ e k y, b = .ask e k ∧ a = k y
  have wf : WellFounded sub := ⟨fun b => by
    induction b with
    | done => exact ⟨_, by rintro _ ⟨e, k, y, h, _⟩; cases h⟩
    | ask e k ih => exact ⟨_, by rintro _ ⟨e', k', y, h, rfl⟩; cases h; exact ih y⟩⟩
  let rk := wf.rank
  have mn : ∀ S : Set (Z × X), ∃ t : AdaptivePlans.Tree E Y, (∃ t, Wins M t S) →
      Wins M t S ∧ ∀ t', Wins M t' S → rk t ≤ rk t' := fun S => by
    by_cases h : ∃ t, Wins M t S
    · obtain ⟨t, ht, hm⟩ := (InvImage.wf rk Ordinal.lt_wf).has_min {t | Wins M t S} h
      exact ⟨t, fun _ => ⟨ht, fun t' h' => not_lt.1 (hm t' h')⟩⟩
    · exact ⟨.done (), fun k => (h k).elim⟩
  choose τ hτ using mn
  let root : AdaptivePlans.Tree E Y → Option E := fun | .done _ => none | .ask e _ => some e
  refine ⟨fun S => root (τ S), fun S => ⟨fun h => ?_, fun h => ?_⟩⟩
  · suffices ∀ o : Ordinal, ∀ S : Set (Z × X), rk (τ S) = o → (∃ t, Wins M t S) → Ends M (fun S => root (τ S)) S from this _ S rfl h
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      intro S hS h
      have w := (hτ S h).1
      cases e : τ S with
      | done u => rw [e] at w; exact .stop (by simp [e, root]) w
      | ask a k =>
        rw [e] at w
        refine .go (e := a) (by simp [e, root]) fun y => ?_
        have h' : ∃ t, Wins M t (upd M a y S) := ⟨_, w y⟩
        refine ih _ ?_ _ rfl h'
        rw [← hS, e]
        exact ((hτ _ h').2 _ (w y)).trans_lt (wf.rank_lt_of_rel ⟨a, k, y, rfl, rfl⟩)
  · induction h with
    | stop _ h => exact ⟨.done (), h⟩
    | @go S e _ _ ih => choose k hk using ih; exact ⟨.ask e k, hk⟩

/-- MAIN 6, RECOVERED: Cascade's adaptive strategies are one plan on standings, the same for every family and question. -/
theorem adaptive_iff_plan : ∃ p : Set (Z × X) → Option E, ∀ (F : X → Prop) (q : X → Z),
    M.adaptive (AdaptivePlans.disagreements F q) ↔ Ends M p (start F q) := by
  obtain ⟨p, hp⟩ := one_plan (Z := Z) M
  refine ⟨p, fun F q => (exists_congr fun t => ?_).trans (hp _)⟩
  rw [wins_iff]
  refine iff_of_eq (congrArg (fun D => AdaptivePlans.separates D _) ?_)
  funext u v
  refine propext ⟨fun ⟨a, b, c⟩ => ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, c⟩, ?_⟩
  rintro ⟨z, z', ⟨a, h1⟩, ⟨b, h2⟩, c⟩; exact ⟨a, b, fun k => c (h1.symm.trans (k.trans h2))⟩

/-- Commitments about the present state alone do not say whether the original answer is known. -/
theorem present_not_enough : ∃ S T : Set (Bool × Unit), Prod.snd '' S = Prod.snd '' T ∧ Known S ∧ ¬ Known T := by
  refine ⟨{(true, ())}, Set.univ, ?_, ?_, fun h => ?_⟩
  · ext; simp
  · rintro a rfl b rfl; rfl
  · have := h (true, ()) trivial (false, ()) trivial; simp at this
end Tests

/-! ## 7. The bounded, undisturbed case: `Settleable` -/
section Settle
open _root_.Cascade.Settling
variable {X B I O : Type}
/-- Following `p` from `Γ`, at most `n` accessible tests lead to a response right throughout the standing reached. -/
def Follows (R : X → B → Prop) (t : I → X → O) (A : Set I) (p : Set X → I ⊕ B) : ℕ → Set X → Prop
  | 0, Γ => ∃ b, p Γ = .inr b ∧ ∀ x ∈ Γ, R x b
  | n + 1, Γ => (∃ b, p Γ = .inr b ∧ ∀ x ∈ Γ, R x b) ∨ ∃ i ∈ A, p Γ = .inl i ∧ ∀ o, Follows R t A p n (cell t Γ i o)

/-- RECOVERED: one plan on standings is optimal for every family and allowance at once. -/
theorem settleable_iff_plan [Nonempty (I ⊕ B)] (R : X → B → Prop) (t : I → X → O) (A : Set I) :
    ∃ p : Set X → I ⊕ B, ∀ n Γ, Settleable R t A n Γ ↔ Follows R t A p n Γ := by
  have c : ∀ Γ, ∃ m : I ⊕ B, ∀ n, Settleable R t A n Γ → (∀ k < n, ¬ Settleable R t A k Γ) →
      (∃ b, m = .inr b ∧ ∀ x ∈ Γ, R x b) ∨ ∃ i ∈ A, m = .inl i ∧ ∃ k, n = k + 1 ∧ ∀ o, Settleable R t A k (cell t Γ i o) := by
    intro Γ
    by_cases h : ∃ n, Settleable R t A n Γ
    · have uniq : ∀ n, Settleable R t A n Γ → (∀ k < n, ¬ Settleable R t A k Γ) → n = Nat.find h := fun n a b =>
        ((Nat.find_eq_iff h).2 ⟨a, b⟩).symm
      cases e : Nat.find h with
      | zero =>
        have := Nat.find_spec h; rw [e, settleable_zero_iff] at this
        obtain ⟨b, hb⟩ := this
        exact ⟨.inr b, fun _ _ _ => .inl ⟨b, rfl, hb⟩⟩
      | succ k =>
        have := Nat.find_spec h; rw [e, settleable_succ_iff] at this
        rcases this with ⟨b, hb⟩ | ⟨i, hi, hc⟩
        · exact ⟨.inr b, fun _ _ _ => .inl ⟨b, rfl, hb⟩⟩
        · exact ⟨.inl i, fun n a b => .inr ⟨i, hi, rfl, k, (uniq n a b).trans e, hc⟩⟩
    · exact ⟨Classical.arbitrary _, fun n a => (h ⟨n, a⟩).elim⟩
  choose p hp using c
  refine ⟨p, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ
    constructor
    · intro h
      have hex : ∃ k, Settleable R t A k Γ := ⟨n, h⟩
      have le : Nat.find hex ≤ n := Nat.find_min' hex h
      rcases hp Γ _ (Nat.find_spec hex) (fun k hk => Nat.find_min hex hk) with ⟨b, e, hb⟩ | ⟨i, hi, e, k, hk, hc⟩
      · cases n with
        | zero => exact ⟨b, e, hb⟩
        | succ n => exact .inl ⟨b, e, hb⟩
      · cases n with
        | zero => omega
        | succ n => exact .inr ⟨i, hi, e, fun o => (ih n (by omega) _).1
            (settleable_mono R t subset_rfl (by omega) subset_rfl (hc o))⟩
    · intro h
      cases n with
      | zero => obtain ⟨b, _, hb⟩ := h; exact (settleable_zero_iff ..).2 ⟨b, hb⟩
      | succ n =>
        rcases h with ⟨b, _, hb⟩ | ⟨i, hi, _, hc⟩
        · exact (settleable_succ_iff ..).2 (.inl ⟨b, hb⟩)
        · exact (settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o => (ih n (by omega) _).2 (hc o)⟩)
end Settle
end Y1
#print axioms Y1.min_iff
#print axioms Y1.isIssue_iff_asks
#print axioms Y1.induced_iff
#print axioms Y1.planOf_settled
#print axioms Y1.single_valued_iff
#print axioms Y1.mentionSome_iff_selection
#print axioms Y1.plans_not_cases
#print axioms Y1.question_blind_to_acceptability
#print axioms Y1.no_rule_for_acceptability
#print axioms Y1.which_is_uniform
#print axioms Y1.whether_not_uniform
#print axioms Y1.content_resolves
#print axioms Y1.occurrence_exceeds_content
#print axioms Y1.resolves_iff_reports
#print axioms Y1.report_exact_iff
#print axioms Y1.test_is_assertion_iff
#print axioms Y1.test_keeps_iff
#print axioms Y1.wins_iff
#print axioms Y1.one_plan
#print axioms Y1.adaptive_iff_plan
#print axioms Y1.present_not_enough
#print axioms Y1.settleable_iff_plan
