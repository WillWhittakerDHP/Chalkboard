import B2Change
set_option autoImplicit false

/-! # Stage 2. Groups that must not stay together.
The one further primitive: a demand may name a *group* of situations of any size that must be broken up, not only a pair.
Answers are still not mentioned until `answers`, which translates a relation "acceptable in" into groups. -/
namespace Rival

section Demands
variable {S A : Type*}

/-- No group in demand is still together among the live situations. -/
def Met (D : Set (Set S)) (Γ : Set S) : Prop := ∀ K ⊆ Γ, K ∉ D
/-- A demand of stage 1, as groups. -/
def pairs (D : Dist S) : Set (Set S) := {K | ∃ x ∈ K, ∃ y ∈ K, D x y}
/-- The groups with no common acceptable answer. -/
def answers (R : S → A → Prop) : Set (Set S) := {K | ¬ ∃ a, ∀ x ∈ K, R x a}
/-- Only the groups with more than `k` members. -/
def above (k : ℕ∞) (D : Set (Set S)) : Set (Set S) := {K | K ∈ D ∧ ¬ K.encard ≤ k}

theorem answers_upper (R : S → A → Prop) : IsUpperSet (answers R) :=
  fun _ _ i h ⟨a, k⟩ => h ⟨a, fun x hx => k x (i hx)⟩
theorem above_upper {k : ℕ∞} {D : Set (Set S)} (h : IsUpperSet D) : IsUpperSet (above k D) :=
  fun _ _ i hK => ⟨h i hK.1, fun k => hK.2 ((Set.encard_le_encard i).trans k)⟩
theorem met_iff {D : Set (Set S)} (h : IsUpperSet D) {Γ : Set S} : Met D Γ ↔ Γ ∉ D :=
  ⟨fun k => k Γ le_rfl, fun k _ i hK => k (h i hK)⟩

/-- Stage 2 extends stage 1 without changing it. -/
theorem met_pairs {D : Dist S} {Γ : Set S} : Met (pairs D) Γ ↔ Quiet Γ D :=
  ⟨fun h x hx y hy d => h Γ le_rfl ⟨x, hx, y, hy, d⟩, fun h _ i ⟨x, hx, y, hy, d⟩ => h x (i hx) y (i hy) d⟩

theorem pairs_upper (D : Dist S) : IsUpperSet (pairs D) := fun _ _ i ⟨x, hx, y, hy, d⟩ => ⟨x, i hx, y, i hy, d⟩

theorem answers_function [Nonempty A] (f : S → A) : answers (fun x a => f x = a) = pairs (seen f) := by
  ext K
  change ¬ _ ↔ _
  rw [← quiet_iff_const, ← met_pairs, met_iff (pairs_upper _), not_not]

/-- WHAT THE NEW PRIMITIVE AMOUNTS TO.  Every group demand comes from a relation "acceptable in", and conversely. -/
theorem upper_iff_answers.{u} {S : Type u} (D : Set (Set S)) :
    IsUpperSet D ↔ ∃ (A : Type u) (R : S → A → Prop), D = answers R := by
  refine ⟨fun h => ⟨{Γ : Set S // Γ ∉ D}, fun x a => x ∈ a.1, ?_⟩, ?_⟩
  · ext K
    exact ⟨fun hK ⟨a, k⟩ => a.2 (h k hK), fun hK => by_contra fun k => hK ⟨⟨K, k⟩, fun _ hx => hx⟩⟩
  · rintro ⟨A, R, rfl⟩; exact answers_upper R

/-- What it does not record: which answers were on offer. -/
theorem names_lost : ∃ R R' : Bool → Bool → Prop, R ≠ R' ∧ answers R = answers R' := by
  refine ⟨fun _ a => a = true, fun _ _ => True, fun h => ?_, ?_⟩
  · have := congrFun (congrFun h true) false; simp at this
  · ext K; exact ⟨fun h _ => h ⟨true, fun _ _ => rfl⟩, fun h _ => h ⟨true, fun _ _ => trivial⟩⟩

/-- Groups of at most `k` situations suffice to state `D`. -/
def Arity (k : ℕ∞) (D : Set (Set S)) : Prop := ∀ K ∈ D, ∃ L ⊆ K, L.encard ≤ k ∧ L ∈ D

theorem pairs_arity (D : Dist S) : Arity 2 (pairs D) := fun _ ⟨x, hx, y, hy, d⟩ =>
  ⟨{x, y}, by rintro z (rfl | rfl) <;> assumption, (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num), x, by simp, y, by simp, d⟩

/-- THE LADDER.  "Name one of the `n` that is not the case" needs groups of `n`: no bound on size is enough. -/
theorem allBut_arity (n : ℕ) (k : ℕ∞) : Arity k (answers fun m a : Fin n => a ≠ m) ↔ (n : ℕ∞) ≤ k := by
  have hu : ∀ K : Set (Fin n), K ∈ answers (fun m a : Fin n => a ≠ m) ↔ K = Set.univ := by
    intro K
    rw [Set.eq_univ_iff_forall]
    simp only [answers, Set.mem_ofPred_eq, not_exists, not_forall, not_not, ne_eq, exists_prop]
    exact forall_congr' fun a => ⟨fun ⟨x, h, e⟩ => e ▸ h, fun h => ⟨a, h, rfl⟩⟩
  have hc : (Set.univ : Set (Fin n)).encard = n := by simp [Set.encard_univ]
  constructor
  · intro h
    obtain ⟨L, -, hl, hL⟩ := h Set.univ ((hu _).2 rfl)
    rw [(hu _).1 hL, hc] at hl; exact hl
  · intro h K hK
    exact ⟨K, le_rfl, by rw [(hu _).1 hK, hc]; exact h, hK⟩

/-- Nor are finite groups: "name a bound". -/
theorem bound_not_finite : let D := answers fun n a : ℕ => n ≤ a
    Set.univ ∈ D ∧ ∀ K ∈ D, ¬ K.Finite ∧ ∃ L ⊂ K, L ∈ D := by
  intro D
  have hf : ∀ K : Set ℕ, K.Finite → K ∉ D := fun K hK h => h ⟨hK.toFinset.sup id, fun x hx =>
    Finset.le_sup (f := id) (hK.mem_toFinset.2 hx)⟩
  refine ⟨fun ⟨a, h⟩ => absurd (h (a + 1) trivial) (by omega), fun K hK => ⟨fun h => hf K h hK, ?_⟩⟩
  obtain ⟨x, hx⟩ : K.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hf K (e ▸ Set.finite_empty) hK
  refine ⟨K \ {x}, ⟨Set.sdiff_subset, fun h => (h hx).2 rfl⟩, fun ⟨a, h⟩ => hK ⟨max a x, fun y hy => ?_⟩⟩
  by_cases e : y = x
  · exact e ▸ le_max_right _ _
  · exact (h y ⟨hy, e⟩).trans (le_max_left _ _)

/-! ### Smallest groups in demand -/

def Least (D : Set (Set S)) (K : Set S) : Prop := K ∈ D ∧ ∀ L ⊂ K, L ∉ D
/-- Every group in demand within `Γ` contains a smallest one. -/
def HasLeast (D : Set (Set S)) (Γ : Set S) : Prop := ∀ K ⊆ Γ, K ∈ D → ∃ L ⊆ K, Least D L

theorem least_pairs {D : Dist S} (hr : ∀ x, ¬ D x x) (K : Set S) :
    Least (pairs D) K ↔ ∃ x y, D x y ∧ K = {x, y} := by
  constructor
  · rintro ⟨⟨x, hx, y, hy, d⟩, h⟩
    refine ⟨x, y, d, by_contra fun e => h {x, y} ?_ ⟨x, by simp, y, by simp, d⟩⟩
    exact LE.le.ssubset_of_ne (by rintro z (rfl | rfl) <;> assumption) (Ne.symm e)
  · rintro ⟨x, y, d, rfl⟩
    refine ⟨⟨x, by simp, y, by simp, d⟩, fun L hL ⟨u, hu, v, hv, e⟩ => hL.2 ?_⟩
    have hu' := hL.1 hu
    have hv' := hL.1 hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd e (hr _)
    · rintro z (rfl | rfl) <;> assumption
    · rintro z (rfl | rfl) <;> assumption
    · exact absurd e (hr _)

end Demands

/-! ### Grounds.  A ground breaks up a group by excluding a member. -/
section Grounds
variable {S P : Type*}

/-- What is live on the grounds `G`. -/
def held (base : Set S) (prem : P → S → Prop) (G : Set P) : Set S := {m | m ∈ base ∧ ∀ p ∈ G, prem p m}

theorem held_anti {base : Set S} {prem : P → S → Prop} {G H : Set P} (h : G ⊆ H) :
    held base prem H ⊆ held base prem G := fun _ hm => ⟨hm.1, fun p hp => hm.2 p (h hp)⟩

theorem subset_held {base : Set S} {prem : P → S → Prop} {G : Set P} {K : Set S} (h : K ⊆ base) :
    K ⊆ held base prem G ↔ ¬ ∃ m ∈ K, ∃ p ∈ G, ¬ prem p m := by
  constructor
  · rintro k ⟨m, hm, p, hp, n⟩; exact n ((k hm).2 p hp)
  · exact fun k m hm => ⟨h hm, fun p hp => by_contra fun n => k ⟨m, hm, p, hp, n⟩⟩

theorem met_held_iff {D : Set (Set S)} {base : Set S} (hc : HasLeast D base) (prem : P → S → Prop) (G : Set P) :
    Met D (held base prem G) ↔ ∀ K ⊆ base, Least D K → ∃ m ∈ K, ∃ p ∈ G, ¬ prem p m := by
  constructor
  · exact fun h K i l => by_contra fun k => h K ((subset_held i).2 k) l.1
  · intro h K i hK
    have ib : K ⊆ base := i.trans fun _ h => h.1
    obtain ⟨L, hL, l⟩ := hc K ib hK
    exact (subset_held (hL.trans ib)).1 (hL.trans i) (h L (hL.trans ib) l)
end Grounds

/-! ### Undisturbing tests: a plan succeeds when each group in demand is broken up on its way -/
section Plans
variable {X ι O A Q : Type*} (t : ι → X → O)

def Splits (i : ι) (K : Set X) : Prop := ∃ x ∈ K, ∃ y ∈ K, t i x ≠ t i y
/-- Followed by the whole group as long as it stays together, the plan reaches a test that splits it. -/
def Breaks : Plan ι O A → Set X → Prop
  | .ret _, _ => False
  | .ask i k, K => Splits t i K ∨ ∀ o, (∀ x ∈ K, t i x = o) → Breaks (k o) K
def Sat (D : Set (Set X)) (p : Plan ι O A) (Γ : Set X) : Prop := ∀ K ⊆ Γ, K ∈ D → Breaks t p K

def cell (Γ : Set X) (i : ι) (o : O) : Set X := {x | x ∈ Γ ∧ t i x = o}

variable {t}
theorem sat_ret {D : Set (Set X)} {a : A} {Γ : Set X} : Sat t D (.ret a : Plan ι O A) Γ ↔ Met D Γ := Iff.rfl
theorem sat_ask {D : Set (Set X)} {i : ι} {k : O → Plan ι O A} {Γ : Set X} :
    Sat t D (.ask i k) Γ ↔ ∀ o, Sat t D (k o) (cell t Γ i o) := by
  constructor
  · intro h o K hK d
    rcases h K (fun x hx => (hK hx).1) d with ⟨x, hx, y, hy, e⟩ | h
    · exact absurd ((hK hx).2.trans (hK hy).2.symm) e
    · exact h o fun x hx => (hK hx).2
  · intro h K hK d
    by_cases s : Splits t i K
    · exact .inl s
    · exact .inr fun o ho => h o K (fun x hx => ⟨hK hx, ho x hx⟩) d

/-- On demands of stage 1 this is stage 1: different records for each demanded pair. -/
theorem sat_pairs {D : Dist X} {p : Plan ι O A} {Γ : Set X} :
    Sat t (pairs D) p Γ ↔ (Sys.mk t fun _ x => x).Settles Γ D p := by
  have hfin : ∀ (p : Plan ι O A) x, (Sys.mk t fun _ x => x).fin p x = x := by
    intro p; induction p with
    | ret a => exact fun _ => rfl
    | ask i k ih => exact fun x => ih _ _
  simp only [Sys.Settles, hfin]
  induction p generalizing Γ with
  | ret a => exact sat_ret.trans (met_pairs.trans (by simp [Quiet, Sys.log]))
  | ask i k ih =>
    simp only [sat_ask, ih, Sys.log, List.cons.injEq, and_imp]
    constructor
    · intro h x hx y hy e l; exact h _ x ⟨hx, rfl⟩ y ⟨hy, e.symm⟩ (by rw [← e] at l; exact l)
    · rintro h o x ⟨hx, rfl⟩ y ⟨hy, e⟩ l; exact h x hx y hy e.symm (by rw [e]; exact l)

/-- Which tests are available, as a state changes with each reading; at most `n` readings. -/
def Allowed (acc : Q → Set ι) (next : Q → ι → O → Q) : Q → Plan ι O A → ℕ → Prop
  | _, .ret _, _ => True
  | _, .ask _ _, 0 => False
  | q, .ask i k, n + 1 => i ∈ acc q ∧ ∀ o, Allowed acc next (next q i o) (k o) n

variable (t) in
/-- `D` can be satisfied on `Γ` within `n` readings from access state `q`. -/
def Can (acc : Q → Set ι) (next : Q → ι → O → Q) (D : Set (Set X)) (q : Q) (n : ℕ) (Γ : Set X) : Prop :=
  ∃ p : Plan ι O Unit, Allowed acc next q p n ∧ Sat t D p Γ

variable {acc : Q → Set ι} {next : Q → ι → O → Q} {D : Set (Set X)}

theorem can_zero {q : Q} {Γ : Set X} : Can t acc next D q 0 Γ ↔ Met D Γ := by
  constructor
  · rintro ⟨_ | ⟨i, k⟩, h, s⟩; exacts [s, h.elim]
  · exact fun h => ⟨.ret (), trivial, h⟩

theorem can_succ {q : Q} {n : ℕ} {Γ : Set X} : Can t acc next D q (n + 1) Γ ↔
    Met D Γ ∨ ∃ i ∈ acc q, ∀ o, Can t acc next D (next q i o) n (cell t Γ i o) := by
  constructor
  · rintro ⟨_ | ⟨i, k⟩, h, s⟩
    · exact .inl s
    · exact .inr ⟨i, h.1, fun o => ⟨k o, h.2 o, sat_ask.1 s o⟩⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨.ret (), trivial, h⟩
    · choose k hk using h
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, sat_ask.2 fun o => (hk o).2⟩

theorem can_mono {n m : ℕ} (h : n ≤ m) : ∀ {q : Q} {Γ : Set X}, Can t acc next D q n Γ → Can t acc next D q m Γ := by
  induction n generalizing m with
  | zero =>
    intro q Γ c
    cases m with
    | zero => exact c
    | succ m => exact can_succ.2 (.inl (can_zero.1 c))
  | succ n ih =>
    intro q Γ c
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact can_succ.2 ((can_succ.1 c).imp id fun ⟨i, hi, k⟩ => ⟨i, hi, fun o => ih (by omega) (k o)⟩)

theorem can_weaken {D' : Set (Set X)} (h : D' ⊆ D) {q : Q} {n : ℕ} {Γ : Set X} :
    Can t acc next D q n Γ → Can t acc next D' q n Γ :=
  fun ⟨p, a, s⟩ => ⟨p, a, fun K i d => s K i (h d)⟩

/-! #### Answers, read off at the end -/

/-- Every ending of the plan names something acceptable in all that is still live there. -/
def Right (R : X → A → Prop) (t : ι → X → O) : Plan ι O A → Set X → Prop
  | .ret a, Γ => ∀ x ∈ Γ, R x a
  | .ask i k, Γ => ∀ o, Right R t (k o) (cell t Γ i o)

/-- THE ADAPTER.  Naming right answers is possible exactly where the groups without one can be broken up. -/
theorem right_iff_can {R : X → A → Prop} {n : ℕ} : ∀ {q : Q} {Γ : Set X},
    (∃ σ : Plan ι O A, Allowed acc next q σ n ∧ Right R t σ Γ) ↔ Can t acc next (answers R) q n Γ := by
  have ret : ∀ {n : ℕ} {q : Q} {Γ : Set X}, Met (answers R) Γ →
      ∃ σ : Plan ι O A, Allowed acc next q σ n ∧ Right R t σ Γ := by
    intro n q Γ h
    obtain ⟨a, h⟩ := not_not.1 ((met_iff (answers_upper R)).1 h)
    exact ⟨.ret a, by cases n <;> trivial, h⟩
  induction n with
  | zero =>
    intro q Γ
    refine ⟨?_, fun h => ret (can_zero.1 h)⟩
    rintro ⟨a | ⟨i, k⟩, h, s⟩
    · exact can_zero.2 ((met_iff (answers_upper R)).2 fun k => k ⟨a, s⟩)
    · exact h.elim
  | succ n ih =>
    intro q Γ
    rw [can_succ]
    constructor
    · rintro ⟨a | ⟨i, k⟩, h, s⟩
      · exact .inl ((met_iff (answers_upper R)).2 fun k => k ⟨a, s⟩)
      · exact .inr ⟨i, h.1, fun o => ih.1 ⟨k o, h.2 o, s o⟩⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact ret h
      · choose k hk using fun o => ih.2 (h o)
        exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

/-! #### No bound on readings -/

/-- `K` is never split by the tests of `J`. -/
def Blind (t : ι → X → O) (J : Set ι) (K : Set X) : Prop := ∀ i ∈ J, ¬ Splits t i K

/-- Access that never changes. -/
abbrev always (J : Set ι) : Unit → Set ι := fun _ => J
abbrev stay : Unit → ι → O → Unit := fun _ _ _ => ()

theorem not_blind_of_breaks {J : Set ι} {K : Set X} (hK : K.Nonempty) : ∀ {p : Plan ι O A} {n : ℕ},
    Allowed (always J) stay () p n → Breaks t p K → ¬ Blind t J K := by
  intro p
  induction p with
  | ret a => exact fun _ h => h.elim
  | ask i k ih =>
    rintro (_ | n) h b
    · exact h.elim
    · by_cases s : Splits t i K
      · exact fun c => c i h.1 s
      · obtain ⟨x, hx⟩ := hK
        refine ih (t i x) (h.2 _) (b.resolve_left s _ fun y hy => ?_)
        by_contra e; exact s ⟨y, hy, x, hx, e⟩

/-- With finitely many tests and no bound: every nonempty group in demand must be split by one of them. -/
theorem unbounded_iff (h0 : ∅ ∉ D) (J : Finset ι) (Γ : Set X) :
    (∃ n, Can t (always ↑J) stay D () n Γ) ↔ ∀ K ⊆ Γ, K.Nonempty → Blind t ↑J K → K ∉ D := by
  constructor
  · rintro ⟨n, p, a, s⟩ K hK hne hb d
    exact not_blind_of_breaks hne a (s K hK d) hb
  · intro h
    have key : ∀ l : List ι, (∀ i ∈ l, i ∈ J) → Allowed (O := O) (always ↑J) stay () (Plan.fixed l) l.length ∧
        ∀ K : Set X, (∃ i ∈ l, Splits t i K) → Breaks t (Plan.fixed l) K := by
      intro l; induction l with
      | nil => exact fun _ => ⟨trivial, by simp⟩
      | cons i l ih =>
        intro hl
        have := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
        refine ⟨⟨hl i (by simp), fun _ => this.1⟩, ?_⟩
        rintro K ⟨j, hj, s⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact .inl s
        · exact .inr fun _ _ => this.2 K ⟨j, hj, s⟩
    obtain ⟨a, b⟩ := key J.toList (by simp)
    refine ⟨_, _, a, fun K hK d => b K ?_⟩
    have hne : K.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => h0 (e ▸ d)
    by_contra hn
    push Not at hn
    exact h K hK hne (fun i hi => hn i (by simpa using hi)) d

/-- **Never.**  With changing access and finitely many outcomes per test, no number of readings suffices iff there is a
set of positions, each with something in demand, that every available test can fail to leave. -/
theorem never_iff (hf : ∀ q, ∀ i ∈ acc q, (Set.range (t i)).Finite) {q : Q} {Γ : Set X} :
    (∀ n, ¬ Can t acc next D q n Γ) ↔ ∃ C : Set (Q × Set X), (q, Γ) ∈ C ∧ ∀ s ∈ C, ¬ Met D s.2 ∧
      ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, cell t s.2 i o) ∈ C := by
  constructor
  · refine fun h => ⟨{s | ∀ n, ¬ Can t acc next D s.1 n s.2}, h, fun s hs => ⟨fun m => hs 0 (can_zero.2 m), fun i hi => ?_⟩⟩
    by_contra hn
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_not] at hn
    choose n hn using hn
    by_cases h0 : ∅ ∈ D
    · -- an empty live set is hopeless unless no outcome is possible
      have hopeless : ∀ (n : ℕ) (q : Q) (Δ : Set X), O → ¬ Can t acc next D q n Δ := by
        intro n
        induction n with
        | zero => exact fun q Δ _ c => can_zero.1 c ∅ (Set.empty_subset _) h0
        | succ n ih =>
          intro q Δ o c
          rcases can_succ.1 c with m | ⟨i, _, c⟩
          · exact m ∅ (Set.empty_subset _) h0
          · exact ih _ _ o (c o)
      exact hs 1 (can_succ.2 (.inr ⟨i, hi, fun o => absurd (hn o) (hopeless _ _ _ o)⟩))
    · refine hs ((hf _ i hi).toFinset.sup n + 1) (can_succ.2 (.inr ⟨i, hi, fun o => ?_⟩))
      by_cases ho : o ∈ Set.range (t i)
      · exact can_mono (Finset.le_sup ((hf _ i hi).mem_toFinset.2 ho)) (hn o)
      · refine can_mono (Nat.zero_le _) (can_zero.2 fun K hK d => h0 ?_)
        rwa [Set.subset_empty_iff.1 fun x hx => ho ⟨x, (hK hx).2⟩] at d
  · rintro ⟨C, hC, h⟩ n
    suffices ∀ n, ∀ s ∈ C, ¬ Can t acc next D s.1 n s.2 from this n _ hC
    intro n
    induction n with
    | zero => exact fun s hs c => (h s hs).1 (can_zero.1 c)
    | succ n ih =>
      intro s hs c
      rcases can_succ.1 c with m | ⟨i, hi, c⟩
      · exact (h s hs).1 m
      · obtain ⟨o, ho⟩ := (h s hs).2 i hi; exact ih _ ho (c o)

/-- Waiting.  If each test of `U` returns to the calendar within `W` days, waiting costs a factor `W + 1`. -/
theorem can_of_recurs {T : ℕ → Set ι} {U : Set ι} {W : ℕ} (hT : ∀ d, (T d).Nonempty)
    (hU : ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w)) : ∀ {n : ℕ} {Γ : Set X} (d : ℕ),
    Can t (always U) stay D () n Γ → Can t T (fun d _ _ => d + 1) D d (n * (W + 1)) Γ := by
  intro n
  induction n with
  | zero => exact fun d c => by rw [Nat.zero_mul]; exact can_zero.2 (can_zero.1 c)
  | succ n ih =>
    intro Γ d c
    rcases can_succ.1 c with m | ⟨i, hi, c⟩
    · exact can_mono (Nat.zero_le _) (can_zero.2 m)
    obtain ⟨w, hw, hiw⟩ := hU i hi d
    have wait : ∀ (w d : ℕ) (Δ : Set X), Δ ⊆ Γ → i ∈ T (d + w) →
        Can t T (fun d _ _ => d + 1) D d (n * (W + 1) + 1 + w) Δ := by
      intro w
      induction w with
      | zero =>
        intro d Δ hΔ h
        refine can_succ.2 (.inr ⟨i, h, fun o => ih _ ?_⟩)
        obtain ⟨p, a, s⟩ := c o
        exact ⟨p, a, fun K hK => s K fun x hx => ⟨hΔ (hK hx).1, (hK hx).2⟩⟩
      | succ w iw =>
        intro d Δ hΔ h
        obtain ⟨j, hj⟩ := hT d
        exact can_succ.2 (.inr ⟨j, hj, fun o => iw (d + 1) _ (fun x hx => hΔ hx.1) (by rwa [show d + 1 + w = d + (w + 1) by omega])⟩)
    exact can_mono (by have := Nat.succ_mul n (W + 1); simp only [Nat.succ_eq_add_one] at this; omega) (wait w d Γ le_rfl hiw)

/-- Tests "is it this one?" remove one situation at a time. -/
theorem one_at_a_time [DecidableEq X] {J : Set (X → Bool)} (hJ : J ⊆ Set.range fun a x => decide (x = a)) :
    ∀ {n : ℕ} {S : Finset X}, n + 1 < S.card → ¬ Can (fun p : X → Bool => p) (always J) stay (pairs fun x y => x ≠ y) () n ↑S := by
  have big : ∀ {S : Finset X}, 1 < S.card → ¬ Met (pairs fun x y => x ≠ y) (↑S : Set X) := fun h m => by
    obtain ⟨x, hx, y, hy, e⟩ := Finset.one_lt_card.1 h; exact met_pairs.1 m x hx y hy e
  intro n
  induction n with
  | zero => exact fun h c => big h (can_zero.1 c)
  | succ n ih =>
    intro S h c
    rcases can_succ.1 c with m | ⟨i, hi, c⟩
    · exact big (by omega) m
    · obtain ⟨a, rfl⟩ := hJ hi
      refine ih (S := S.erase a) (by have := Finset.pred_card_le_card_erase (s := S) (a := a); omega) ?_
      convert c false using 1
      ext x; simp [cell, and_comm]

/-! #### Leaving a short list -/

/-- The least size of list that must sometimes be left. -/
noncomputable def leftOver (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) (D : Set (Set X)) (q : Q) (n : ℕ)
    (Γ : Set X) : ℕ∞ := sInf {k | Can t acc next (above k D) q n Γ}

theorem leftOver_le_iff {q : Q} {n : ℕ} {Γ : Set X} {k : ℕ∞} :
    leftOver t acc next D q n Γ ≤ k ↔ Can t acc next (above k D) q n Γ := by
  refine ⟨fun h => ?_, fun h => sInf_le h⟩
  have hne : {k | Can t acc next (above k D) q n Γ}.Nonempty :=
    ⟨⊤, can_mono (Nat.zero_le _) (can_zero.2 fun K _ (d : K ∈ above ⊤ D) => d.2 le_top)⟩
  exact can_weaken (D := above (sInf {k | Can t acc next (above k D) q n Γ}) D)
    (fun K (d : K ∈ above k D) => ⟨d.1, fun e => d.2 (e.trans h)⟩) (csInf_mem hne)

theorem leftOver_zero_iff (h0 : ∅ ∉ D) {q : Q} {n : ℕ} {Γ : Set X} :
    leftOver t acc next D q n Γ = 0 ↔ Can t acc next D q n Γ := by
  rw [← nonpos_iff_eq_zero, leftOver_le_iff]
  have : above 0 D = D := by
    ext K; exact ⟨fun d => d.1, fun d => ⟨d, fun e => h0 (Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 e) ▸ d)⟩⟩
  rw [this]

theorem answers_orList (R : X → A → Prop) (k : ℕ∞) :
    answers (fun x => Sum.elim (R x) fun C : Set X => x ∈ C ∧ C.encard ≤ k) = above k (answers R) := by
  ext K
  simp only [answers, above, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl,
    Sum.elim_inr, not_or]
  refine and_congr_right fun _ => not_congr ⟨fun ⟨C, h⟩ => ?_, fun h => ⟨K, fun x hx => ⟨hx, h⟩⟩⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (Set.encard_le_encard fun x hx => (h x hx).1).trans (h x hx).2
end Plans
end Rival
