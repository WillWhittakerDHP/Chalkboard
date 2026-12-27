import New
/-! Verifier's attempts to supply missing capabilities from B3's own theory. -/
set_option autoImplicit false
namespace V2.B3S
open B3 Inquiry.Resolution Cascade.Settling Cascade.Settling.Remedies Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Inquiry.DisturbingTests (BoundedDisturbance.Tree)
variable {X Y A ι O E P : Type}

/-! ### 12: a verdict computed from lists; `none` = gave up -/
def verdict (r : X → Y → Bool) (xs : List X) : ℕ → List Y → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | n + 1, y :: ys => if xs.all (r · y) then some true else verdict r xs n ys

theorem verdict_sound (r : X → Y → Bool) (xs : List X) (n : ℕ) (ys : List Y) (hys : ∀ y, (∃ x ∈ xs, r x y) → y ∈ ys)
    (hx : xs ≠ []) (b : Bool) (h : verdict r xs n ys = some b) :
    b = true ↔ {x | x ∈ xs} ∈ mentionSome (fun x y => r x y = true) := by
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
    ∀ x ∈ after (fun (_ : Unit) => not) [()] '' {false}, x = true := by simp [after]
/-- the present family determines the effect of learning `I` about the past iff `I` is a union of fibres. -/
theorem past_info_iff (eff : E → X → X) (w : List E) (I : Set X) :
    (∀ S T : Set X, after eff w '' S = after eff w '' T → after eff w '' (S ∩ I) = after eff w '' (T ∩ I)) ↔
      ∀ x y, after eff w x = after eff w y → (x ∈ I → y ∈ I) := by
  constructor
  · intro h x y e hx
    have := (h {x} {y} (by simp only [Set.image_singleton, e])).subset ⟨x, ⟨rfl, hx⟩, rfl⟩
    obtain ⟨z, ⟨rfl, hz⟩, -⟩ := this; exact hz
  · have key (h : ∀ x y, after eff w x = after eff w y → (x ∈ I → y ∈ I)) (S T : Set X)
        (e : after eff w '' S ⊆ after eff w '' T) : after eff w '' (S ∩ I) ⊆ after eff w '' (T ∩ I) := by
      rintro _ ⟨x, ⟨hx, hI⟩, rfl⟩
      obtain ⟨y, hy, he⟩ := e ⟨x, hx, rfl⟩
      exact ⟨y, ⟨hy, h x y he.symm hI⟩, he⟩
    exact fun h S T e => (key h S T e.subset).antisymm (key h T S e.superset)


/-! ### 16 -/
/-- test `false` reads the first bit and clears it; test `true` reads the second. -/
def D16 : Model (Bool × Bool) Bool Bool := ⟨fun e x => if e then x.2 else x.1, fun e x => if e then x else (false, x.2)⟩
theorem three_values : let S := {x | D16.run (preset [false]) x = [true]}
    (∀ x ∈ S, x.1 = true) ∧ (∀ x ∈ S, (D16.final [false] x).1 = false) ∧ S ∉ partIssue (D16.read true) := by
  refine ⟨fun x h => by simpa [Model.run, preset, D16] using h, fun x _ => rfl, fun ⟨a, h⟩ => ?_⟩
  exact absurd ((h (true, true) rfl).trans (h (true, false) rfl).symm) (by decide)

/-! ### 8 -/
def r8 : Option Bool → Bool × Bool → Bool | none, x => x.1 | some j, x => if x.1 = j then x.2 else false
def e8 : Option Bool → Bool × Bool → Bool × Bool | none, x => x | some j, x => if x.1 = j then x else (x.1, false)
def D8 : Model (Bool × Bool) (Option Bool) Bool := ⟨r8, e8⟩
theorem lists_fail (w : List (Option Bool)) : ∃ m, D8.run (preset w) (m, true) = D8.run (preset w) (m, false) := by
  induction w with
  | nil => exact ⟨true, rfl⟩
  | cons e w ih =>
    obtain _ | j := e
    · exact ih.imp fun m h => congrArg (m :: ·) h
    · exact ⟨!j, by cases j <;> simp [Model.run, preset, D8, r8, e8]⟩
def σ8 : Tree (Option Bool) Bool := .ask none fun m => .ask (some m) fun _ => .done ()
theorem strategy_works : ∀ x : Bool × Bool, (D8.run σ8 x).getLast? = some x.2 := by decide
#eval D8.run σ8 (true, true)

/-! ### 11: parity of two bits needs two readings -/
def t2 (i : Bool) (x : Bool × Bool) : Bool := if i then x.2 else x.1
def R2 (x : Bool × Bool) (a : Bool) : Prop := a = xor x.1 x.2
theorem two_suffice : Settleable R2 t2 Set.univ 2 Set.univ := (settleable_iff_get ..).2
  (.inr ⟨false, trivial, fun a => .inr ⟨true, trivial, fun b => ⟨xor a b, by rintro x ⟨⟨-, rfl⟩, rfl⟩; rfl⟩⟩⟩)
theorem one_fails : ¬ Settleable R2 t2 Set.univ 1 Set.univ := by
  rw [settleable_iff_get]
  rintro (⟨a, h⟩ | ⟨i, -, h⟩)
  · exact absurd ((h (true, true) trivial).symm.trans (h (true, false) trivial)) (by decide)
  · obtain ⟨a, h⟩ := h true
    cases i
    · exact absurd ((h (true, true) ⟨trivial, rfl⟩).symm.trans (h (true, false) ⟨trivial, rfl⟩)) (by decide)
    · exact absurd ((h (true, true) ⟨trivial, rfl⟩).symm.trans (h (false, true) ⟨trivial, rfl⟩)) (by decide)

/-! ### 19 -/
abbrev May (done : P → Prop) (ok : P → Set ι) (next : P → ι → O → P) : ℕ → P → Prop :=
  Can done (fun p => {io : ι × O | io.1 ∈ ok p}) (fun p io (_ : Unit) => next p io.1 io.2)
theorem may_of_can [Nonempty O] {done : P → Prop} {ok : P → Set ι} {next : P → ι → O → P} {n : ℕ} {p : P}
    (h : Can done ok next n p) : May done ok next n p := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih => exact h.imp_right fun ⟨i, hi, h⟩ => ⟨(i, Classical.arbitrary O), hi, fun _ => ih (h _)⟩
theorem may_not_can : May (P := Bool) (ι := Unit) (O := Bool) (· = true) (fun _ => Set.univ) (fun _ _ o => o) 1 false ∧
    ∀ n, ¬ Can (S := Bool) (ι := Unit) (O := Bool) (· = true) (fun _ => Set.univ) (fun _ _ o => o) n false :=
  ⟨.inr ⟨((), true), trivial, fun _ => rfl⟩, fun n => not_can_of_trap (C := {false})
    (by rintro _ rfl; exact ⟨by simp, fun _ _ => ⟨false, rfl⟩⟩) n _ rfl⟩

/-! ### 20 -/
def out (t : ι → X → O) : BoundedDisturbance.Tree ι O Y → X → Y | .done y, _ => y | .ask i k, x => out t (k (t i x)) x
theorem out_ok {R : X → Y → Prop} {t : ι → X → O} (σ : BoundedDisturbance.Tree ι O Y) {Γ : Set X}
    (h : Leaves (fun y Γ => ∀ x ∈ Γ, R x y) t σ Γ) : ∀ x ∈ Γ, R x (out t σ x) := by
  induction σ generalizing Γ with
  | done y => exact h
  | ask i k ih => exact fun x hx => ih _ (h (t i x)) x ⟨hx, rfl⟩

/-! ### 10, 14: grounds -/
theorem withdraw_mono (base : Set X) (prem : P → X → Prop) {S T : Set P} (h : S ⊆ T) :
    Cascade.Support.fam base prem T ⊆ Cascade.Support.fam base prem S := fun _ hx => ⟨hx.1, fun p hp => hx.2 p (h hp)⟩
def rep (_ : Bool) (x : Bool) : Prop := x = true
theorem one_or_two_reports : Cascade.Support.fam Set.univ rep {true} = Cascade.Support.fam Set.univ rep {true, false} ∧
    Cascade.Support.fam Set.univ rep ({true} \ {true}) ∉ partIssue id ∧
    Cascade.Support.fam Set.univ rep ({true, false} \ {true}) ∈ partIssue id := by
  refine ⟨by ext x; simp [Cascade.Support.fam, rep], fun h => ?_, ⟨true, fun x hx => hx.2 false (by simp)⟩⟩
  exact absurd (resolved_iff_alike.1 h true ⟨trivial, by simp⟩ false ⟨trivial, by simp⟩) (by decide)
/-- `true` rests on `false`: withdrawing `false` removes both, re-admitting it restores only itself. -/
theorem readmission : (({true, false} : Set Bool) \ {g | g = false ∨ g = true}) ∪ {false} ≠ {true, false} := by
  intro h; have : true ∈ ({true, false} : Set Bool) := by simp
  rw [← h] at this; simp at this
theorem runs_agree {R : X → Y → Prop} {t : ι → X → O} {σ σ' : BoundedDisturbance.Tree ι O Y} {Γ : Set X}
    (h : Leaves (fun y Γ => ∀ x ∈ Γ, R x y) t σ Γ) (h' : Leaves (fun y Γ => ∀ x ∈ Γ, R x y) t σ' Γ) {x : X} (hx : x ∈ Γ)
    (h1 : ∀ a b, R x a → R x b → a = b) : out t σ x = out t σ' x := h1 _ _ (out_ok _ h _ hx) (out_ok _ h' _ hx)
theorem runs_may_differ : let R := fun (x : Bool) (y : Fin 3) => y ≠ if x then 1 else 0
    let σ : BoundedDisturbance.Tree Unit Bool (Fin 3) := .done 2; let σ' := .ask () fun b => .done (if b then 0 else 1)
    Leaves (fun y Γ => ∀ x ∈ Γ, R x y) (fun _ => id) σ Set.univ ∧ Leaves (fun y Γ => ∀ x ∈ Γ, R x y) (fun _ => id) σ' Set.univ ∧
      ∀ x, out (fun _ => id) σ x ≠ out (fun _ => id) σ' x := by
  refine ⟨fun x _ => by revert x; decide, fun o x hx => ?_, by decide⟩
  obtain ⟨-, rfl⟩ := hx; revert x; decide
#print axioms verdict_sound
#print axioms verdict_returns
#print axioms past_info_iff
#print axioms three_values
#print axioms lists_fail
#print axioms strategy_works
#print axioms two_suffice
#print axioms one_fails
#print axioms runs_agree
#print axioms runs_may_differ
#print axioms may_not_can
#print axioms may_of_can
#print axioms one_or_two_reports
end V2.B3S
