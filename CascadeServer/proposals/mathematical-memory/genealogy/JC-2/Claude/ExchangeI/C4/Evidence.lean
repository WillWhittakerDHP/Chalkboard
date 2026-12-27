import Main

/-! # Evidence for the smallest Inquiry: computation, separating cases, an outside client.  Mathlib and `Main` only. -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Small

/-! ## Computed verdicts (capability 12) -/

section Compute
variable {X E O : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype O]
variable (T : E → X → O → X → Bool) (d : Finset X → Bool)

abbrev acts : Acts X E O := fun e x o x' => T e x o x' = true
def postF (e : E) (o : O) (S : Finset X) : Finset X := Finset.univ.filter fun x' => ∃ x ∈ S, T e x o x' = true
def goal : Set (Set X) := {S | ∃ F : Finset X, d F = true ∧ (F : Set X) = S}

def V : ℕ → Finset X → Bool
  | 0, S => d S
  | n + 1, S => d S || decide (∃ e, (∀ x ∈ S, ∃ o x', T e x o x' = true) ∧ ∀ o, V n (postF T e o S) = true)

theorem coe_postF (e : E) (o : O) (S : Finset X) : (postF T e o S : Set X) = post (acts T) e o S := by
  ext; simp [postF, post]

theorem mem_goal (S : Finset X) : (S : Set X) ∈ goal d ↔ d S = true :=
  ⟨fun ⟨F, h, e⟩ => Finset.coe_injective e ▸ h, fun h => ⟨S, h, rfl⟩⟩

theorem V_iff (n : ℕ) (S : Finset X) : V T d n S = true ↔ WinIn (acts T) (goal d) n S := by
  induction n generalizing S with
  | zero => exact (mem_goal d S).symm
  | succ n ih => simp only [V, Bool.or_eq_true, decide_eq_true_eq, ih, coe_postF, WinIn, mem_goal]; rfl

theorem V_succ {n : ℕ} {S : Finset X} (h : V T d n S = true) : V T d (n + 1) S = true := by
  induction n generalizing S with
  | zero => simp only [V, Bool.or_eq_true]; exact .inl h
  | succ n ih =>
    rw [V, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    exact h.imp_right fun ⟨e, ho, h⟩ => ⟨e, ho, fun o => ih (h o)⟩

theorem V_mono {n m : ℕ} (h : n ≤ m) {S : Finset X} (hS : V T d n S = true) : V T d m S = true := by
  induction h with
  | refl => exact hS
  | step _ ih => exact V_succ T d ih

theorem win_iff_V (S : Finset X) : Win (acts T) (goal d) S ↔ ∃ n, V T d n S = true := by
  refine ⟨fun w => ?_, fun ⟨n, h⟩ => ((V_iff T d n S).1 h).win⟩
  generalize hU : (S : Set X) = U at w
  induction w generalizing S with
  | now h => subst hU; exact ⟨0, (mem_goal d S).1 h⟩
  | ask e ho _ ih =>
    subst hU
    choose n hn using fun o => ih o (postF T e o S) (coe_postF T e o S)
    refine ⟨Finset.univ.sup n + 1, ?_⟩
    rw [V, Bool.or_eq_true, decide_eq_true_eq]
    exact .inr ⟨e, ho, fun o => V_mono T d (Finset.le_sup (Finset.mem_univ o)) (hn o)⟩

inductive Verdict | settles | never | gaveUp deriving DecidableEq, Repr

/-- Nothing new is won with one more act. -/
def Stable (n : ℕ) : Prop := ∀ S, V T d (n + 1) S = true → V T d n S = true
instance (n : ℕ) : Decidable (Stable T d n) := by unfold Stable; infer_instance

def verdict (fuel : ℕ) (S : Finset X) : Verdict :=
  if V T d fuel S then .settles else if Stable T d fuel then .never else .gaveUp

theorem Stable.succ {n : ℕ} (h : Stable T d n) : Stable T d (n + 1) := by
  intro S hS
  rw [V, Bool.or_eq_true, decide_eq_true_eq] at hS ⊢
  exact hS.imp_right fun ⟨e, ho, k⟩ => ⟨e, ho, fun o => h _ (k o)⟩

theorem Stable.all {n : ℕ} (h : Stable T d n) {m : ℕ} {S : Finset X} (hS : V T d m S = true) : V T d n S = true := by
  have st : ∀ k, Stable T d (n + k) := fun k => by
    induction k with
    | zero => exact h
    | succ k ih => exact ih.succ
  have dn : ∀ k, V T d (n + k) S = true → V T d n S = true := fun k => by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h' => ih (st k S h')
  exact dn m (V_mono T d (Nat.le_add_left m n) hS)

theorem verdict_settles {fuel : ℕ} {S : Finset X} (h : verdict T d fuel S = .settles) :
    Win (acts T) (goal d) S := by
  unfold verdict at h
  split_ifs at h with h1
  exact (win_iff_V T d S).2 ⟨_, h1⟩

theorem verdict_never {fuel : ℕ} {S : Finset X} (h : verdict T d fuel S = .never) :
    ¬ Win (acts T) (goal d) S := by
  unfold verdict at h
  split_ifs at h with h1 h2
  rw [win_iff_V]
  exact fun ⟨m, hm⟩ => h1 (h2.all T d hm)

/-- With fuel `2 ^ |X|` it does not give up. -/
theorem verdict_returns {fuel : ℕ} (h : 2 ^ Fintype.card X ≤ fuel) (S : Finset X) :
    verdict T d fuel S ≠ .gaveUp := by
  have key : Stable T d fuel := by
    by_contra hn
    have ns : ∀ k ≤ fuel, ¬ Stable T d k := fun k hk hs => hn fun S hS => V_mono T d hk (hs.all T d hS)
    let W (k : ℕ) : Finset (Finset X) := Finset.univ.filter fun S => V T d k S = true
    have grow : ∀ k ≤ fuel + 1, k ≤ (W k).card := fun k => by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        refine (Nat.succ_le_succ (ih (by omega))).trans (Finset.card_lt_card ?_)
        have := ns k (by omega)
        unfold Stable at this
        push Not at this
        obtain ⟨S, h1, h2⟩ := this
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun S hS => ?_, fun e => ?_⟩
        · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact V_succ T d hS
        · have : S ∈ W k := e ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
          exact h2 (Finset.mem_filter.1 this).2
    have := (grow _ le_rfl).trans (Finset.card_le_univ _)
    rw [Fintype.card_finset] at this
    omega
  unfold verdict
  split_ifs <;> simp

end Compute

/-! ## Cases -/
namespace Cases

/-- 1.  Single answers: a nonempty state resolves iff the answer is constant on it. -/
theorem single {X Z : Type*} (q : X → Z) {S : Set X} (hS : S.Nonempty) :
    S ∈ issue (fun x z => q x = z) ↔ ∀ x ∈ S, ∀ x' ∈ S, q x = q x' :=
  ⟨fun ⟨_, h⟩ x hx x' hx' => (h x hx).trans (h x' hx').symm,
    fun h => hS.elim fun x hx => ⟨q x, fun x' hx' => h x' hx' x hx⟩⟩

/-! 2. -/
inductive Status | is (b : Bool) | inapplicable | unsettled | impossible deriving DecidableEq, Repr
def status {X : Type} (S : List X) (q : X → Option Bool) : Status :=
  match S.map q with
  | [] => .impossible
  | a :: l => if l.all (· == a) then (match a with | some b => .is b | none => .inapplicable) else .unsettled

theorem four : status [()] (fun _ => some false) = .is false ∧ status [()] (fun _ => none) = .inapplicable ∧
    status [some true, some false] id = .unsettled ∧ status [] (id : Option Bool → _) = .impossible ∧
    status [()] (fun _ => some ((none : Option Bool).getD false)) = .is false := by decide

/-! 3. -/
theorem exact_test {X E O Z : Type*} [Nonempty Z] (t : E → X → O) (e : E) (q : X → Z) (S : Set X) :
    (Open (reading t) e S ∧ ∀ o, post (reading t) e o S ∈ issue fun x z => q x = z) ↔
      ∀ x ∈ S, ∀ x' ∈ S, t e x = t e x' → q x = q x' := by
  constructor
  · rintro ⟨-, h⟩ x hx x' hx' he
    obtain ⟨z, hz⟩ := h (t e x)
    exact (hz x ⟨x, hx, rfl, rfl⟩).trans (hz x' ⟨x', hx', he.symm, rfl⟩).symm
  · refine fun h => ⟨exact_open _ _ _ _, fun o => ?_⟩
    obtain hn | hne := (post (reading t) e o S).eq_empty_or_nonempty
    · exact hn ▸ (empty_mem_issue_iff _).2 ‹_›
    · refine (single q hne).2 ?_
      rintro _ ⟨x, hx, h1, rfl⟩ _ ⟨x', hx', h2, rfl⟩
      exact h x hx x' hx' (h1.trans h2.symm)

/-- A test that says nothing in situation `2`. -/
def mute : Acts (Fin 3) Unit (Fin 3) := fun _ x o x' => x ≠ 2 ∧ o = x ∧ x' = x
theorem mute_blocked : (∀ o, post mute () o Set.univ ∈ issue fun x (z : Fin 3) => x = z) ∧
    ¬ Win mute (issue fun x (z : Fin 3) => x = z) Set.univ := by
  refine ⟨fun o => ⟨o, ?_⟩, fun w => ?_⟩
  · rintro _ ⟨x, -, -, h, rfl⟩; exact h.symm
  · cases w with
    | now h => obtain ⟨z, h⟩ := h; exact absurd ((h 0 trivial).trans (h 1 trivial).symm) (by decide)
    | ask e h _ => obtain ⟨_, _, h, -⟩ := h 2 trivial; exact h rfl

/-! 5, 6, 7. -/
def Two (x : Fin 3) (y : Bool) : Prop := x = 1 ∨ (x = 0 ∧ y = false) ∨ (x = 2 ∧ y = true)
theorem overlapping : ¬ ∃ (Z : Type) (q : Fin 3 → Z), issue Two = issue fun x z => q x = z := by
  rintro ⟨Z, q, h⟩
  have a : ({0, 1} : Set (Fin 3)) ∈ issue Two := ⟨false, by rintro x (rfl | rfl) <;> simp [Two]⟩
  have b : ({1, 2} : Set (Fin 3)) ∈ issue Two := ⟨true, by rintro x (rfl | rfl) <;> simp [Two]⟩
  rw [h] at a b
  obtain ⟨z, hz⟩ := a
  obtain ⟨z', hz'⟩ := b
  have hu : (Set.univ : Set (Fin 3)) ∈ issue Two := h ▸ ⟨z, fun x _ => by
    have e : z = z' := (hz 1 (by simp)).symm.trans (hz' 1 (by simp))
    fin_cases x
    exacts [hz 0 (by simp), hz 1 (by simp), (hz' 2 (by simp)).trans e.symm]⟩
  obtain ⟨y, hy⟩ := hu
  have h0 := hy 0 trivial; have h2 := hy 2 trivial
  simp [Two] at h0 h2; simp [h0] at h2

theorem triangle : (∀ x x' : Fin 3, ({x, x'} : Set (Fin 3)) ∈ issue fun x (y : Fin 3) => x ≠ y) ∧
    Set.univ ∉ issue fun x (y : Fin 3) => x ≠ y := by
  refine ⟨fun x x' => ?_, fun ⟨y, hy⟩ => hy y trivial rfl⟩
  have : ∀ x x' : Fin 3, ∃ y, x ≠ y ∧ x' ≠ y := by decide
  obtain ⟨y, h, h'⟩ := this x x'
  exact ⟨y, by rintro _ (rfl | rfl) <;> assumption⟩

/-- Unbounded sets of numbers contain no smallest unbounded set; `mem_iff_least` needs its finiteness. -/
theorem no_least : Set.univ ∉ issue (fun n k : ℕ => n ≤ k) ∧ least (issue fun n k : ℕ => n ≤ k)ᶜ Set.univ = ∅ := by
  refine ⟨fun ⟨k, h⟩ => absurd (h (k + 1) trivial) (by omega), Set.eq_empty_iff_forall_notMem.2 ?_⟩
  rintro P ⟨-, hP⟩
  obtain ⟨p, hp⟩ : P.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl; exact hP.prop ⟨0, by simp⟩
  have : P \ {p} ∈ (issue fun n k : ℕ => n ≤ k)ᶜ := fun ⟨k, h⟩ => hP.prop ⟨max k p, fun x hx => by
    by_cases e : x = p
    · omega
    · have := h x ⟨hx, e⟩; omega⟩
  exact (hP.le_of_le this Set.sdiff_subset hp).2 rfl

/-! 8.  A lock opens under one of two keys, shown by the mode; the wrong key destroys what is inside. -/
inductive Try | mode | key (b : Bool)
/-- Situation: contents, right key, still intact. -/
def lock : Acts (Bool × Bool × Bool) Try (Option Bool) :=
  exact (fun e x => match e with
    | .mode => some x.2.1
    | .key b => if x.2.2 && x.2.1 == b then some x.1 else none)
  (fun e x => match e with
    | .mode => x
    | .key b => (x.1, x.2.1, x.2.2 && x.2.1 == b))
def contents : Set (Set (Bool × Bool × Bool)) := issue fun x z => x.1 = z
def intact (m : Bool) : Set (Bool × Bool × Bool) := {x | x.2 = (m, true)}

def opener : Plan Try (Option Bool) Bool :=
  .ask .mode fun m => .ask (.key (m.getD false)) fun c => .stop (c.getD false)

theorem opener_good : opener.Good lock (fun x z => x.1 = z) {x | x.2.2 = true} := by
  unfold lock
  rw [Plan.good_exact_iff]
  rintro ⟨c, m, i⟩ hx
  cases (show i = true from hx)
  cases c <;> cases m <;> rfl

theorem spoiled (w : List Try) : ∀ (m : Bool) (S : Set (Bool × Bool × Bool)),
    (true, m, false) ∈ S → (false, m, false) ∈ S → ¬ Fixed lock contents w S := by
  induction w with
  | nil => rintro m S h h' ⟨z, hz⟩; exact absurd ((hz _ h).trans (hz _ h').symm) (by simp)
  | cons e w ih =>
    rintro m S h h' ⟨-, k⟩
    cases e with
    | mode => exact ih m (post lock .mode (some m) S) ⟨_, h, rfl, rfl⟩ ⟨_, h', rfl, rfl⟩ (k (some m))
    | key b => exact ih m (post lock (.key b) none S) ⟨_, h, rfl, rfl⟩ ⟨_, h', rfl, rfl⟩ (k none)

theorem no_list (w : List Try) : ∀ S : Bool → Set (Bool × Bool × Bool), (∀ m, intact m ⊆ S m) →
    ¬ ∀ m, Fixed lock contents w (S m) := by
  induction w with
  | nil =>
    intro S hS h
    obtain ⟨z, hz⟩ := h true
    exact absurd ((hz (true, true, true) (hS _ rfl)).trans (hz (false, true, true) (hS _ rfl)).symm) (by simp)
  | cons e w ih =>
    intro S hS h
    cases e with
    | mode =>
      refine ih (fun m => post lock .mode (some m) (S m)) (fun m x hx => ⟨x, hS m hx, ?_, rfl⟩) fun m => (h m).2 _
      exact congrArg (fun p => some p.1) hx
    | key b =>
      refine spoiled w (!b) _ ?_ ?_ ((h (!b)).2 none)
      · exact ⟨(true, !b, true), hS _ rfl, by cases b <;> rfl, by cases b <;> rfl⟩
      · exact ⟨(false, !b, true), hS _ rfl, by cases b <;> rfl, by cases b <;> rfl⟩

theorem choosing_beats_lists : Win lock contents {x | x.2.2 = true} ∧ ∀ w, ¬ Fixed lock contents w {x | x.2.2 = true} :=
  ⟨(Plan.win_iff _ _ _).2 ⟨_, opener_good⟩, fun w h => no_list w (fun _ => {x | x.2.2 = true})
    (fun m x hx => congrArg Prod.snd hx) fun _ => h⟩

/-! 9.  Tests "is it `n`?": each number is established by one reading, no strategy names every number. -/
def isIt : ℕ → ℕ → Bool := fun n x => decide (x = n)
theorem each_not_all : (∀ x : ℕ, ∃ e, ∀ x', isIt e x' = isIt e x → x' = x) ∧
    ¬ Win (reading isIt) (issue fun x z : ℕ => x = z) Set.univ := by
  refine ⟨fun x => ⟨x, fun x' h => by simpa [isIt] using h⟩, ?_⟩
  refine Win.not_iff.2 ⟨{U | U.Infinite}, Set.infinite_univ, fun U hU => ⟨?_, fun e _ => ⟨false, ?_⟩⟩⟩
  · rintro ⟨z, hz⟩; exact hU ((Set.finite_singleton z).subset hz)
  · refine (hU.sdiff (Set.finite_singleton e)).mono ?_
    rintro x ⟨hx, hne⟩
    exact ⟨x, hx, by simpa [isIt] using hne, rfl⟩

/-! 10, 14.  Reports. -/
/-- Every reporter `g : Bool` says the fact itself. -/
def rep : Acts Bool Bool Bool := reading fun _ x => x
def one : List (Entry Bool Bool) := [(true, some true)]
def two : List (Entry Bool Bool) := [(true, some true), (false, some true)]
/-- Withdraw what reporter `g` said. -/
def retract (g : Bool) (h : List (Entry Bool Bool)) : List (Entry Bool Bool) :=
  h.map fun a => if a.1 = g then (a.1, none) else a

theorem mem_says {g : Bool} {r : Option Bool} {S : Set Bool} {x : Bool} :
    x ∈ im (Entry.rel rep (g, r)) S ↔ x ∈ S ∧ (r = none ∨ r = some x) := by
  cases r <;> simp [im, Entry.rel, rep, reading, exact, eq_comm]

theorem same_now_apart_later :
    replay rep Set.univ one = {true} ∧ replay rep Set.univ two = {true} ∧
      replay rep Set.univ (retract true one) = Set.univ ∧ replay rep Set.univ (retract true two) = {true} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> cases x <;> simp [replay, one, two, retract, mem_says]

/-- So the transcript is needed: no operation on states withdraws a report. -/
theorem state_is_not_enough : ¬ ∃ F : Set Bool → Set Bool, ∀ h,
    replay rep Set.univ (retract true h) = F (replay rep Set.univ h) := by
  rintro ⟨F, hF⟩
  obtain ⟨h1, h2, h3, h4⟩ := same_now_apart_later
  have a := hF one; have b := hF two
  rw [h1, h3] at a; rw [h2, h4, ← a] at b
  have : false ∈ ({true} : Set Bool) := b ▸ Set.mem_univ false
  cases this

/-- Striking out a whole entry whose act changed the subject need not enlarge: `Still` is used in `withdraw_entry`. -/
theorem striking_an_act : ∃ T : Acts Bool Unit Unit, ¬ replay T {true} [((), none)] ⊆ replay T {true} [] :=
  ⟨fun _ _ _ x' => x' = false, fun h => by
    have : false ∈ ({true} : Set Bool) := h ⟨true, rfl, (), rfl⟩
    cases this⟩

/-- Withdrawing a source and re-admitting one of its two reports does not restore the start. -/
def pair : Acts (Bool × Bool) Bool Bool := reading fun g x => cond g x.1 x.2
theorem readmission : let start : List (Entry Bool Bool) := [(true, some true), (false, some true)]
    let back : List (Entry Bool Bool) := [] ++ [(true, some true)]
    replay pair Set.univ start = {(true, true)} ∧ (true, false) ∈ replay pair Set.univ back := by
  refine ⟨?_, ⟨(true, false), trivial, rfl, rfl⟩⟩
  ext ⟨a, b⟩
  constructor
  · rintro ⟨_, ⟨_, -, h1, rfl⟩, h2, h3⟩
    cases h3
    exact Prod.ext h1 h2
  · intro h; cases h; exact ⟨(true, true), ⟨(true, true), trivial, rfl, rfl⟩, rfl, rfl⟩

/-- Two grounds that support only jointly: contents attached to single grounds do not do it, on the same situations;
`dependence_is_situation` does it on larger ones. -/
theorem joint_support_needs_room : ∃ σ : Set Bool → Set Bool, Antitone σ ∧
    ¬ ∃ c : Bool → Set Bool, ∀ C, σ C = ⋂ g ∈ C, c g := by
  refine ⟨fun C => {x | C = Set.univ → x = true}, fun C D h x hx hC => hx (Set.univ_subset_iff.1 (hC ▸ h)), ?_⟩
  rintro ⟨c, hc⟩
  have hg (g : Bool) : c g = Set.univ := by
    have := hc {g}
    rw [Set.biInter_singleton] at this
    rw [← this]
    refine Set.eq_univ_of_forall fun x h => absurd (h ▸ Set.mem_univ (!g) : (!g) ∈ ({g} : Set Bool)) (by cases g <;> simp)
  have := hc Set.univ
  simp only [hg, Set.iInter_univ] at this
  have h : false ∈ {x : Bool | True → x = true} := this.symm ▸ Set.mem_univ false
  cases h trivial

/-! 11.  Two bits: two readings, not one. -/
def bits : Fin 2 → Bool × Bool → Bool := fun i x => if i = 0 then x.1 else x.2
def both : Plan (Fin 2) Bool (Bool × Bool) := .ask 0 fun a => .ask 1 fun b => .stop (a, b)
theorem both_good : both.Good (reading bits) (fun x y => x = y) Set.univ ∧ both.Within 2 ∧
    (both.run bits (fun _ x => x) (true, false)).1.length = 2 :=
  ⟨(Plan.good_exact_iff _ _ _ _ _).2 (by rintro ⟨a, b⟩ -; rfl), fun _ _ => trivial, rfl⟩
theorem one_not_enough : ¬ WinIn (reading bits) (issue fun x (y : Bool × Bool) => x = y) 1 Set.univ := by
  rintro (⟨y, h⟩ | ⟨e, -, h⟩)
  · exact absurd ((h (true, true) trivial).trans (h (false, false) trivial).symm) (by simp)
  · obtain ⟨y, hy⟩ := h true
    fin_cases e
    · exact absurd ((hy (true, true) ⟨_, trivial, rfl, rfl⟩).trans (hy (true, false) ⟨_, trivial, rfl, rfl⟩).symm) (by simp)
    · exact absurd ((hy (true, true) ⟨_, trivial, rfl, rfl⟩).trans (hy (false, true) ⟨_, trivial, rfl, rfl⟩).symm) (by simp)

/-! Boundary for conjunction: either bit can be read, and only one. -/
def once : Bool → Bool × Bool × Bool → Bool → Bool × Bool × Bool → Bool := fun e x o x' =>
  !x.2.2 && (o == cond e x.1 x.2.1) && (x' == (x.1, x.2.1, true))
def bit (e : Bool) : Set (Set (Bool × Bool × Bool)) := issue fun x z => cond e x.1 x.2.1 = z
def fresh : Set (Bool × Bool × Bool) := {x | x.2.2 = false}
theorem conjunction_fails : (∀ e, Win (acts once) (bit e) fresh) ∧ ¬ Win (acts once) (bit true ∩ bit false) fresh := by
  have op (e : Bool) : Open (acts once) e fresh := by
    rintro ⟨a, b, u⟩ hu; cases (show u = false from hu)
    exact ⟨cond e a b, (a, b, true), by simp [acts, once]⟩
  refine ⟨fun e => .ask e (op e) fun o => .now ⟨o, ?_⟩, fun w => ?_⟩
  · rintro x' ⟨⟨a, b, u⟩, -, h⟩
    simp only [acts, once, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2, h.1.2]
  · cases w with
    | now h =>
      obtain ⟨z, hz⟩ := h.1
      exact absurd ((hz (true, true, false) rfl).trans (hz (false, true, false) rfl).symm) (by simp)
    | ask e _ h =>
      have m (a b : Bool) : (a, b, true) ∈ post (acts once) e (cond e a b) fresh :=
        ⟨(a, b, false), rfl, by simp [acts, once]⟩
      replace h := h true
      generalize hU : post (acts once) e true fresh = U at h
      have m1 : (true, true, true) ∈ U := hU ▸ by simpa using m true true
      cases h with
      | now h =>
        cases e with
        | true =>
          obtain ⟨z, hz⟩ := h.2
          have m2 : (true, false, true) ∈ U := hU ▸ m true false
          exact absurd ((hz _ m1).trans (hz _ m2).symm) (by simp)
        | false =>
          obtain ⟨z, hz⟩ := h.1
          have m2 : (false, true, true) ∈ U := hU ▸ m false true
          exact absurd ((hz _ m1).trans (hz _ m2).symm) (by simp)
      | ask e' ho _ => obtain ⟨_, _, h⟩ := ho _ m1; simp [acts, once] at h

/-- The same facts computed: `settles`, `never`, and `gaveUp` when the fuel is too short to know. -/
def agree (e : Bool) (S : Finset (Bool × Bool × Bool)) : Bool :=
  decide (∀ x ∈ S, ∀ x' ∈ S, cond e x.1 x.2.1 = cond e x'.1 x'.2.1)
def freshF : Finset (Bool × Bool × Bool) := Finset.univ.filter fun x => x.2.2 = false
#eval (verdict once (agree true) 1 freshF, verdict once (fun S => agree true S && agree false S) 0 freshF,
  verdict once (fun S => agree true S && agree false S) 1 freshF)

/-- Alternatives: each branch may settle a different disjunct. -/
theorem alternatives_strict : let I b : Set (Set Bool) := {S | S ⊆ {b}}
    Win rep (I true ∪ I false) Set.univ ∧ ¬ (Win rep (I true) Set.univ ∨ Win rep (I false) Set.univ) := by
  have no (b : Bool) : ¬ Win rep {S : Set Bool | S ⊆ {b}} Set.univ := by
    refine Win.not_of_inseparable (P := {!b}) (fun _ _ h h' => h.trans h') (Set.subset_univ _)
      (fun h => absurd (h rfl) (by cases b <;> simp)) fun e _ => ⟨!b, ?_⟩
    rintro x rfl; exact ⟨rfl, rfl⟩
  refine ⟨.ask true (exact_open _ _ _ _) fun o => .now ?_, fun h => h.elim (no true) (no false)⟩
  cases o
  · right; rintro _ ⟨x, -, h, rfl⟩; exact h
  · left; rintro _ ⟨x, -, h, rfl⟩; exact h

/-! 15. -/
theorem change_not_learning : im (fun _ x' : Bool => x' = false) {true} = {false} ∧
    ∀ A : Set Bool, ({true} : Set Bool) ∩ A ≠ {false} := by
  refine ⟨by ext; simp [im], fun A h => ?_⟩
  exact absurd ((h ▸ rfl : false ∈ ({true} : Set Bool) ∩ A).1) (by simp)

/-! 16.  Test `A` reads the first bit and clears both.  After it read `true`: the original first bit was `true`, the
present one is `false`, and what a reading of the second bit would have given is open. -/
def wipe : Acts (Bool × Bool) Unit Bool := exact (fun _ x => x.1) (fun _ _ => (false, false))
theorem three_dates : let S := post (carry (Bool × Bool) wipe) () true (origin id Set.univ)
    (∀ p ∈ S, p.1.1 = true) ∧ (∀ p ∈ S, p.2.1 = false) ∧ (∃ p ∈ S, p.1.2 = true) ∧ ∃ p ∈ S, p.1.2 = false := by
  refine ⟨?_, ?_, ⟨((true, true), (false, false)), ⟨((true, true), (true, true)), ⟨trivial, rfl⟩, rfl, rfl, rfl⟩, rfl⟩,
    ⟨((true, false), (false, false)), ⟨((true, false), (true, false)), ⟨trivial, rfl⟩, rfl, rfl, rfl⟩, rfl⟩⟩
  · rintro ⟨z, x'⟩ ⟨⟨_, x⟩, ⟨-, h⟩, h1, h2, h3⟩
    simp only [id] at h h1; subst h h1; exact h2
  · rintro ⟨z, x'⟩ ⟨⟨_, x⟩, -, -, -, h3⟩
    exact (congrArg Prod.fst h3).symm

/-! 17.  Dates are responses: a client. -/
theorem warrant_persists {D : Type*} {S S' : Set (D → Bool)} (h : S' ⊆ S) (t : D) (ht : ∀ x ∈ S, x t = true) :
    ∀ x ∈ S', x t = true := fun x hx => ht x (h hx)
theorem warrant_moves : ∃ S : Set (ℕ → Bool), (∀ x ∈ S, x 0 = true) ∧ ¬ ∀ x ∈ S, x 1 = true :=
  ⟨{fun n => decide (n = 0)}, by simp, by simp⟩

/-! ## What the primitive needs, and what it does not give -/

/-- Changing the situation cannot be coded away: no exact undisturbing tests, on any finite state of any situations and
any issue closed under subsets, give the lock's two verdicts. -/
theorem effect_is_needed {X' E' O' : Type*} (t : E' → X' → O') {I : Set (Set X')} (hI : Down I) (h1 : ∅ ∈ I)
    {S : Set X'} (hS : S.Finite) :
    ¬ ((Win (reading t) I S ↔ Win lock contents {x | x.2.2 = true}) ∧
      ((∃ w, Fixed (reading t) I w S) ↔ ∃ w, Fixed lock contents w {x | x.2.2 = true})) := fun ⟨h, h'⟩ =>
  let ⟨w, hw⟩ := h'.1 ((win_reading_iff t hI h1 hS).1 (h.2 choosing_beats_lists.1))
  choosing_beats_lists.2 w hw

/-- A door that a wrong key resets to an unknown one of its two modes; `none` is open.  Looking changes nothing. -/
def door : Acts (Option Bool) Try (Option (Option Bool)) := fun e x o x' => match e with
  | .mode => o = some x ∧ x' = x
  | .key b => o = none ∧ (if x = some b ∨ x = none then x' = none else x' ≠ none)

def isOpen : Set (Set (Option Bool)) := {S | S ⊆ {none}}

/-- **An act with several outcomes can need choice where nothing is ever lost**: the family is finite and closed, the
issue is about the present and preserved by every act, a strategy settles it, and no fixed list does. -/
theorem noise_needs_choice : (∀ e o, ∀ S ∈ isOpen, post door e o S ∈ isOpen) ∧ Win door isOpen Set.univ ∧
    ∀ w, ¬ Fixed door isOpen w Set.univ := by
  refine ⟨?_, ?_, fun w => ?_⟩
  · rintro (_ | b) o S hS x' ⟨x, hx, h⟩ <;> cases hS hx
    · exact h.2
    · simpa [door] using h.2
  · refine .ask .mode (fun x _ => ⟨some x, x, rfl, rfl⟩) fun o => ?_
    rcases o with _ | _ | m
    · refine .now ?_; rintro x' ⟨x, -, h, -⟩; cases h
    · refine .now ?_; rintro x' ⟨x, -, h, h'⟩; cases h; exact h'
    · refine .ask (.key m) (fun x hx => ?_) fun o => .now ?_
      · obtain ⟨_, -, h, rfl⟩ := hx; cases h; exact ⟨none, none, rfl, by simp⟩
      · rintro x' ⟨_, ⟨_, -, h, rfl⟩, h1, h2⟩
        cases h; simpa using h2
  · have : ∃ m : Bool, ∀ S : Set (Option Bool), some m ∈ S → ¬ Fixed door isOpen w S := by
      induction w with
      | nil => exact ⟨true, fun S h hS => by cases hS h⟩
      | cons e w ih =>
        obtain ⟨m, hm⟩ := ih
        cases e with
        | mode => exact ⟨m, fun S h hF => hm (post door .mode (some (some m)) S) ⟨_, h, rfl, rfl⟩ (hF.2 _)⟩
        | key b => exact ⟨!b, fun S h hF => hm (post door (.key b) none S) ⟨_, h, rfl, by cases b <;> simp⟩ (hF.2 none)⟩
    obtain ⟨m, hm⟩ := this
    exact hm _ trivial

/-- Not supplied: being right from some time on without knowing when.  Guessing `0` until "yes" is right in the end at
every number, and `each_not_all` says that no strategy settles the question. -/
theorem right_in_the_end : ∃ guess : List Bool → ℕ, ∀ x, ∃ N, ∀ n ≥ N,
    guess ((List.range n).map fun e => isIt e x) = x := by
  refine ⟨fun l => if true ∈ l then l.idxOf true else 0, fun x => ⟨x + 1, fun n hn => ?_⟩⟩
  have hx : true ∈ (List.range n).map fun e => isIt e x := List.mem_map.2 ⟨x, by simp; omega, by simp [isIt]⟩
  have h : ((List.range n).map fun e => isIt e x).idxOf true < ((List.range n).map fun e => isIt e x).length :=
    List.idxOf_lt_length_iff.2 hx
  have h' := List.getElem_idxOf h
  rw [List.getElem_map, List.getElem_range] at h'
  exact (ite_eq_left hx).trans (of_decide_eq_true h').symm

end Cases

/-! ## An outside client, restated: tests that remove links for good (18(c)) -/
namespace Losing

/-- An organization (`k`, with possible links `Λ k`), the links in effect in each state, and where the thing is. -/
structure Sys (K : Type) (Λ : K → Type) (I B : Type) where
  org : K
  on : I → Set (Λ org)
  at_ : B

variable {K I B E O Y : Type} {Λ : K → Type}
variable (st : E → I) (look : ∀ k, E → Set (Λ k) → B → O) (move : E → O → B → B) (loses : E → Prop)

def rd (e : E) (x : Sys K Λ I B) : O := look x.org e (x.on (st e)) x.at_
def ef (e : E) (x : Sys K Λ I B) : Sys K Λ I B :=
  ⟨x.org, fun i => x.on i ∩ {a | loses e → a ∈ x.on (st e)}, move e (rd st look e x) x.at_⟩

variable [Preorder I]
/-- The links are out of effect at or below `m`. -/
def cut (m : I) (x : Sys K Λ I B) : Sys K Λ I B := ⟨x.org, fun i => {a | a ∈ x.on i ∧ ¬ i ≤ m}, x.at_⟩

theorem step_cut {m : I} {e : E} (h : ¬ st e ≤ m) (x : Sys K Λ I B) :
    rd st look e (cut m x) = rd st look e x ∧
      ef st look move loses e (cut m x) = cut m (ef st look move loses e x) := by
  have hon : (cut m x).on (st e) = x.on (st e) := Set.ext fun a => and_iff_left h
  have hr : rd st look e (cut m x) = rd st look e x := by unfold rd; rw [hon]; rfl
  refine ⟨hr, ?_⟩
  unfold ef
  rw [hr, hon]
  unfold cut
  congr 1
  funext i; ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem run_cut {m : I} (p : Plan E O Y) (x : Sys K Λ I B)
    (h : ∀ a ∈ (p.run (rd st look) (ef st look move loses) x).1, ¬ st a.1 ≤ m) :
    (p.run (rd st look) (ef st look move loses) (cut m x)).2.2 = (p.run (rd st look) (ef st look move loses) x).2.2 := by
  induction p generalizing x with
  | stop y => rfl
  | ask e k ih =>
    simp only [Plan.run, List.forall_mem_cons] at h ⊢
    obtain ⟨h1, h2⟩ := step_cut st look move loses h.1 x
    rw [h1, h2]
    exact ih _ _ h.2

/-- A strategy that settles a question about the original on which `x` and its cut differ puts `x` in some state at or
below the one cut. -/
theorem imposes {Z : Type} (p : Plan E O Z) (F : Set (Sys K Λ I B)) (q : Sys K Λ I B → Z)
    (hp : p.Good (carry Z (exact (rd st look) (ef st look move loses))) (fun a z => a.1 = z) (origin q F))
    {x : Sys K Λ I B} {m : I} (hx : x ∈ F) (hc : cut m x ∈ F) (hq : q (cut m x) ≠ q x) :
    ∃ a ∈ (p.run (rd st look) (ef st look move loses) x).1, st a.1 ≤ m := by
  by_contra hn
  push Not at hn
  have e : carry Z (exact (rd st look) (ef st look move loses)) =
      exact (fun e a => rd st look e a.2) (fun e a => (a.1, ef st look move loses e a.2)) := by
    funext e a o a'
    simp only [carry, exact, Prod.ext_iff, eq_iff_iff]
    tauto
  rw [e, Plan.good_exact_iff] at hp
  have r (p : Plan E O Z) (z : Z) (x : Sys K Λ I B) :
      (p.run (fun e a => rd st look e a.2) (fun e a => (a.1, ef st look move loses e a.2)) (z, x)).2.1.1 = z ∧
      (p.run (fun e a => rd st look e a.2) (fun e a => (a.1, ef st look move loses e a.2)) (z, x)).2.2 =
        (p.run (rd st look) (ef st look move loses) x).2.2 := by
    induction p generalizing x with
    | stop y => exact ⟨rfl, rfl⟩
    | ask e k ih => exact ih _ _
  have h1 := hp (q x, x) ⟨hx, rfl⟩
  have h2 := hp (q (cut m x), cut m x) ⟨hc, rfl⟩
  rw [(r _ _ _).1, (r _ _ _).2] at h1 h2
  exact hq (h2.trans ((run_cut st look move loses p x hn).trans h1.symm))

end Losing

end Small

#print axioms Small.verdict_settles
#print axioms Small.verdict_never
#print axioms Small.verdict_returns
#print axioms Small.Cases.choosing_beats_lists
#print axioms Small.Cases.each_not_all
#print axioms Small.Cases.state_is_not_enough
#print axioms Small.Cases.conjunction_fails
#print axioms Small.Cases.joint_support_needs_room
#print axioms Small.Losing.imposes
#print axioms Small.Cases.effect_is_needed
#print axioms Small.Cases.noise_needs_choice
#print axioms Small.Cases.right_in_the_end
