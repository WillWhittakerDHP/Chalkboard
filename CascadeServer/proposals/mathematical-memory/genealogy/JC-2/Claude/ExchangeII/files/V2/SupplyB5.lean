import B5New
/-! Verifier's attempts to supply missing capabilities from B5's own theory (Mathlib + B5 theory files only). -/
set_option autoImplicit false
namespace V2.B5S
open B5
variable {X Y A ι O P E : Type}

/-! ### 12: a verdict computed from lists; `none` = gave up -/
def verdict (r : X → Y → Bool) (xs : List X) : ℕ → List Y → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | n + 1, y :: ys => if xs.all (r · y) then some true else verdict r xs n ys

theorem verdict_sound (r : X → Y → Bool) (xs : List X) (n : ℕ) (ys : List Y) (hys : ∀ y, (∃ x ∈ xs, r x y) → y ∈ ys)
    (hx : xs ≠ []) (b : Bool) (h : verdict r xs n ys = some b) :
    b = true ↔ Shared (fun x y => r x y = true) {x | x ∈ xs} := by
  have key : ∀ n ys, verdict r xs n ys = some b → (b = true ↔ ∃ y ∈ ys, ∀ x ∈ xs, r x y = true) := by
    intro n ys
    induction ys generalizing n with
    | nil => intro h; cases n <;> simp_all [verdict]
    | cons y ys ih =>
      cases n with
      | zero => intro h; simp [verdict] at h
      | succ n =>
        intro h
        by_cases hc : xs.all (r · y)
        · simp only [verdict, hc, ite_true, Option.some.injEq] at h
          subst h; simp only [true_iff]; exact ⟨y, by simp, by simpa using hc⟩
        · simp only [verdict, hc] at h
          rw [ih n (by simpa using h)]
          simp only [List.all_eq_true] at hc
          simp only [List.mem_cons, exists_eq_or_imp, hc, false_or]
  rw [key n ys h]
  obtain ⟨x0, h0⟩ := List.exists_mem_of_ne_nil xs hx
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨y, hys y ⟨x0, h0, h x0 h0⟩, h⟩⟩

theorem verdict_returns (r : X → Y → Bool) (xs : List X) (ys : List Y) (n : ℕ) (h : ys.length ≤ n) :
    verdict r xs n ys ≠ none := by
  induction ys generalizing n with
  | nil => cases n <;> simp [verdict]
  | cons y ys ih =>
    obtain _ | n := n
    · simp at h
    · simp only [verdict]; split_ifs
      exacts [by simp, ih n (by simpa using h)]
#eval verdict (fun x y : Fin 3 => x != y) [0, 1] 5 [0, 1, 2]
#eval verdict (fun x y : Fin 3 => x != y) [0, 1, 2] 5 [0, 1, 2]
#eval verdict (fun x y : Fin 3 => x != y) [0, 1, 2] 2 [0, 1, 2]

/-! ### 15: change and learning on one family -/
/-- learning never turns one settled answer into another; a change can. -/
theorem learning_keeps {q : X → A} {S T : Set X} (hT : T ⊆ S) (hne : T.Nonempty) {a b : A} (h : ∀ x ∈ S, q x = a)
    (h' : ∀ x ∈ T, q x = b) : a = b := hne.elim fun x hx => (h x (hT hx)).symm.trans (h' x hx)
theorem change_turns : (∀ x ∈ ({false} : Set Bool), x = false) ∧
    ∀ x ∈ run (fun (_ : Unit) => not) [()] '' {false}, x = true := by simp [run]
/-- the present family determines the effect of learning `I` about the past iff `I` is a union of fibres. -/
theorem past_info_iff (eff : E → X → X) (w : List E) (I : Set X) :
    (∀ S T : Set X, run eff w '' S = run eff w '' T → run eff w '' (S ∩ I) = run eff w '' (T ∩ I)) ↔
      ∀ x y, run eff w x = run eff w y → (x ∈ I → y ∈ I) := by
  constructor
  · intro h x y e hx
    have := (h {x} {y} (by simp only [Set.image_singleton, e])).subset ⟨x, ⟨rfl, hx⟩, rfl⟩
    obtain ⟨z, ⟨rfl, hz⟩, -⟩ := this; exact hz
  · have key (h : ∀ x y, run eff w x = run eff w y → (x ∈ I → y ∈ I)) (S T : Set X)
        (e : run eff w '' S ⊆ run eff w '' T) : run eff w '' (S ∩ I) ⊆ run eff w '' (T ∩ I) := by
      rintro _ ⟨x, ⟨hx, hI⟩, rfl⟩
      obtain ⟨y, hy, he⟩ := e ⟨x, hx, rfl⟩
      exact ⟨y, ⟨hy, h x y he.symm hI⟩, he⟩
    exact fun h S T e => (key h S T e.subset).antisymm (key h T S e.superset)

/-! ### 16: original, present and unperformed reading -/
/-- test `false` reads the first bit and clears it; test `true` reads the second. -/
def rd (e : Bool) (x : Bool × Bool) : Bool := if e then x.2 else x.1
def ef (e : Bool) (x : Bool × Bool) : Bool × Bool := if e then x else (false, x.2)
theorem three_values : let S := {x | readings rd ef [false] x = [true]}
    (∀ x ∈ S, x.1 = true) ∧ (∀ x ∈ S, (run ef [false] x).1 = false) ∧ ¬ Shared (fun x a => rd true x = a) S := by
  refine ⟨fun x h => by simpa [readings, rd] using h, fun x _ => rfl, fun ⟨a, h⟩ => ?_⟩
  have h1 := h (true, true) (by simp [readings, rd])
  have h2 := h (true, false) (by simp [readings, rd])
  exact absurd (h1.trans h2.symm) (by decide)
/-- Criterion for the original value by strategies: positions are sets of (original, present). -/
theorem original_iff (read : E → X → Y) (eff : E → X → X) (q : X → A) (F : Set X) :
    (¬ Wins (Shared (fun p : X × X => fun a => q p.1 = a)) (fun _ => (Set.univ : Set E))
        (fun S e y => (fun p : X × X => (p.1, eff e p.2)) '' {p | p ∈ S ∧ read e p.2 = y}) ((fun x => (x, x)) '' F)) ↔
      ∃ C : Set (Set (X × X)), (fun x => (x, x)) '' F ∈ C ∧ ∀ S ∈ C, ¬ Shared (fun p : X × X => fun a => q p.1 = a) S ∧
        ∀ e ∈ (Set.univ : Set E), ∃ y, (fun p : X × X => (p.1, eff e p.2)) '' {p | p ∈ S ∧ read e p.2 = y} ∈ C := not_wins_iff
/-- undisturbed: reading all of finitely many tests does as well as any strategy. -/
theorem fixed_as_good {R : X → Y → Prop} {t : ι → X → O} {B : Set ι} {n : ℕ} {Γ : Set X} (h : Settled R t B n Γ) :
    ∀ x ∈ Γ, Shared R {y | y ∈ Γ ∧ ∀ i ∈ B, t i y = t i x} := fun x hx =>
  h.shared_of_agree (fun _ h => h.1) ⟨x, hx, fun _ _ => rfl⟩ fun i hi _ ha _ hb => (ha.2 i hi).trans (hb.2 i hi).symm

/-! ### 19: allowed by some outcome / ensured by every outcome -/
abbrev May (G : P → Prop) (acc : P → Set ι) (next : P → ι → O → P) : ℕ → P → Prop :=
  Win G (fun p => {io : ι × O | io.1 ∈ acc p}) (fun p io (_ : Unit) => next p io.1 io.2)
theorem may_of_win [Nonempty O] {G : P → Prop} {acc : P → Set ι} {next : P → ι → O → P} {n : ℕ} {p : P}
    (h : Win G acc next n p) : May G acc next n p :=
  h.sim (· = ·) (by rintro _ _ rfl; exact id)
    (by rintro p _ rfl i hi; exact ⟨(i, Classical.arbitrary O), hi, fun _ => ⟨Classical.arbitrary O, rfl⟩⟩) rfl le_rfl
theorem may_not_win : May (P := Bool) (ι := Unit) (O := Bool) (· = true) (fun _ => Set.univ) (fun _ _ o => o) 1 false ∧
    ∀ n, ¬ Win (P := Bool) (ι := Unit) (O := Bool) (· = true) (fun _ => Set.univ) (fun _ _ o => o) n false :=
  ⟨.inr ⟨((), true), trivial, fun _ => rfl⟩, fun _ h => not_wins_iff.2 ⟨{false}, rfl, by
    rintro _ rfl; exact ⟨by simp, fun _ _ => ⟨false, rfl⟩⟩⟩ h.wins⟩

/-! ### 20: there is no procedure object in B5, so one must be added -/
inductive Proc (ι O Y : Type) | stop (y : Y) | ask (i : ι) (k : O → Proc ι O Y)
def Proc.out (t : ι → X → O) : Proc ι O Y → X → Y | .stop y, _ => y | .ask i k, x => (k (t i x)).out t x
def Proc.cost (t : ι → X → O) : Proc ι O Y → X → ℕ | .stop _, _ => 0 | .ask i k, x => (k (t i x)).cost t x + 1
theorem settled_iff_proc {R : X → Y → Prop} {t : ι → X → O} {B : Set ι} {n : ℕ} {Γ : Set X} (h : Settled R t B n Γ) :
    ∃ p : Proc ι O Y, ∀ x ∈ Γ, R x (p.out t x) ∧ p.cost t x ≤ n := by
  induction n generalizing Γ with
  | zero => exact h.imp' .stop fun y hy x hx => ⟨hy x hx, le_rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ | ⟨i, -, h⟩ := h
    · exact ⟨.stop y, fun x hx => ⟨hy x hx, Nat.zero_le _⟩⟩
    · choose k hk using fun o => ih (h o)
      exact ⟨.ask i k, fun x hx => ⟨(hk _ x ⟨hx, rfl⟩).1, Nat.succ_le_succ (hk _ x ⟨hx, rfl⟩).2⟩⟩
theorem runs_agree {R : X → Y → Prop} {t : ι → X → O} {p p' : Proc ι O Y} {x : X} (h : R x (p.out t x))
    (h' : R x (p'.out t x)) (h1 : ∀ a b, R x a → R x b → a = b) : p.out t x = p'.out t x := h1 _ _ h h'
theorem runs_may_differ : ∃ p p' : Proc Unit Bool (Fin 3), ∀ x : Bool,
    (p.out (fun _ => id) x).val ≠ (if x then 1 else 0) ∧ (p'.out (fun _ => id) x).val ≠ (if x then 1 else 0) ∧
      p.out (fun _ => id) x ≠ p'.out (fun _ => id) x :=
  ⟨.stop 2, .ask () fun b => .stop (if b then 0 else 1), by decide⟩

/-! ### 8: a strategy beats every list.  State (place, bit); `none` reads the place; `some j` reads the bit if the place
is `j` and otherwise wipes it. -/
def r8 : Option Bool → Bool × Bool → Bool | none, x => x.1 | some j, x => if x.1 = j then x.2 else false
def e8 : Option Bool → Bool × Bool → Bool × Bool | none, x => x | some j, x => if x.1 = j then x else (x.1, false)
theorem lists_fail (w : List (Option Bool)) : ∃ m, readings r8 e8 w (m, true) = readings r8 e8 w (m, false) := by
  induction w with
  | nil => exact ⟨true, rfl⟩
  | cons e w ih =>
    obtain _ | j := e
    · exact ih.imp fun m h => congrArg (m :: ·) h
    · exact ⟨!j, by cases j <;> simp [readings, r8, e8]⟩
theorem strategy_works (x : Bool × Bool) : r8 (some (r8 none x)) (e8 none x) = x.2 := by revert x; decide

/-! ### 9: each case is established by one reading; no procedure that always ends answers all cases -/
def is (i x : ℕ) : Bool := x == i
theorem each_case (x : ℕ) : Shared (fun y a : ℕ => y = a) {y | is x y = is x x} := ⟨x, fun y hy => by simpa [is] using hy⟩
theorem no_procedure : ¬ Wins (Shared (fun y a : ℕ => y = a)) (fun _ => Set.univ) (cell is) Set.univ := by
  refine not_wins_iff.2 ⟨{S | S.Infinite}, Set.infinite_univ, fun S hS => ⟨fun ⟨a, h⟩ => ?_, fun i _ => ⟨false, ?_⟩⟩⟩
  · exact hS ((Set.finite_singleton a).subset fun x hx => h x hx)
  · exact (Set.Infinite.sdiff hS (Set.finite_singleton i)).mono (by rintro x ⟨hx, hi⟩; exact ⟨hx, by simpa [is] using hi⟩)

/-! ### 18(a) for overlapping answers, Mathlib only -/
theorem choice_iff_minimal [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {J : Set ι} {Γ : Set X} (hΓ : Γ.Finite) :
    (∀ x ∈ Γ, Shared R {y | y ∈ Γ ∧ ∀ i ∈ J, t i y = t i x}) ↔
      ∀ T ⊆ Γ, Minimal (fun T => ¬ Shared R T) T → ∃ i ∈ J, ∃ x ∈ T, ∃ y ∈ T, t i x ≠ t i y := by
  constructor
  · intro h T hT hm
    by_contra! hn
    obtain ⟨x, hx⟩ : T.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hm.1 (e ▸ shared_empty)
    exact hm.1 ((h x (hT hx)).mono fun y hy => ⟨hT hy, fun i hi => hn i hi y hy x hx⟩)
  · intro h x _
    by_contra hn
    obtain ⟨T, hT, hm⟩ := exists_minimal_not_shared (hΓ.subset (by rintro _ ⟨h, -⟩; exact h)) hn
    obtain ⟨i, hi, a, ha, b, hb, hab⟩ := h T (fun _ h => (hT h).1) hm
    exact hab (((hT ha).2 i hi).trans ((hT hb).2 i hi).symm)
#print axioms no_procedure
#print axioms choice_iff_minimal
#print axioms three_values
#print axioms verdict_returns
#print axioms verdict_sound
#print axioms past_info_iff
#print axioms original_iff
#print axioms may_not_win
#print axioms settled_iff_proc
#print axioms runs_may_differ
#print axioms lists_fail
end V2.B5S
