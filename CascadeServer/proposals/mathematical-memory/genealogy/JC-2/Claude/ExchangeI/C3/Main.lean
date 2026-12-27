import CascadeMemory.Inquiry.DisturbingTests.PerformedTests
import CascadeMemory.Settling.Strategies.Settleability

set_option autoImplicit false

/-! # One performance of a strategy, and one comparison lemma -/

namespace C3

open Cascade.Inquiry.DisturbingTests
open BoundedDisturbance (Tree)
open AdaptivePlans (Model)

universe u v w x x'
variable {X : Type x} {X' : Type x'} {E : Type u} {Y : Type v} {A : Type w}

/-- Perform `t` from state `x`: the tests with their readings, the response, and the state at the end. -/
def play (M : Model X E Y) : Tree E Y A → X → List (E × Y) × A × X
  | .done a, x => ([], a, x)
  | .ask e k, x =>
    let r := play M (k (M.read e x)) (M.effect e x)
    ((e, M.read e x) :: r.1, r.2)

/-- **Comparison.** A relation between a remaining strategy and two states that makes the next readings agree and
passes to the next position gives equal records and equal responses, and holds at the end. -/
theorem play_congr {M : Model X E Y} {M' : Model X' E Y} {ρ : Tree E Y A → X → X' → Prop}
    (step : ∀ e k x x', ρ (.ask e k) x x' →
      M.read e x = M'.read e x' ∧ ρ (k (M.read e x)) (M.effect e x) (M'.effect e x')) :
    ∀ (t : Tree E Y A) {x : X} {x' : X'}, ρ t x x' →
      (play M t x).1 = (play M' t x').1 ∧ (play M t x).2.1 = (play M' t x').2.1 ∧
        ∃ a, ρ (.done a) (play M t x).2.2 (play M' t x').2.2
  | .done a, _, _, h => ⟨rfl, rfl, a, h⟩
  | .ask e k, x, x', h => by
    obtain ⟨hr, hρ⟩ := step e k x x' h
    obtain ⟨h1, h2, h3⟩ := play_congr step _ hρ
    simp only [play, ← hr]
    exact ⟨by rw [h1], h2, h3⟩

/-! ## The existing traversals are its projections -/

theorem play_run (M : Model X E Y) (t : AdaptivePlans.Tree E Y) (x : X) :
    (play M t x).1.map Prod.snd = M.run t x := by
  induction t generalizing x with
  | done => rfl
  | ask e k ih => simp [play, Model.run, ih]

theorem play_asks {X E Y : Type} (M : Model X E Y) (t : AdaptivePlans.Tree E Y) (x : X) :
    (play M t x).1.map Prod.fst = M.asks t x := by
  induction t generalizing x with
  | done => rfl
  | ask e k ih => simp [play, Model.asks, ih]

theorem play_final (M : Model X E Y) (t : Tree E Y A) (x : X) :
    (play M t x).2.2 = M.final ((play M t x).1.map Prod.fst) x := by
  induction t generalizing x with
  | done => rfl
  | ask e k ih => simp [play, Model.final_cons, ih]

/-- The model of tests that change nothing. -/
def still (r : E → X → Y) : Model X E Y := ⟨r, fun _ x => x⟩

theorem play_still_run (r : X → E → Y) (t : Tree E Y A) (x : X) :
    (play (still fun e x => r x e) t x).2.1 = t.run r x := by
  induction t with
  | done => rfl
  | ask e k ih => exact ih _

theorem play_still_path (r : X → E → Y) (t : Tree E Y A) (x : X) :
    (play (still fun e x => r x e) t x).1.map Prod.fst = t.path r x := by
  induction t with
  | done => rfl
  | ask e k ih => exact congrArg (e :: ·) (ih _)

/-! ## Two states that a class of tests cannot tell apart -/

/-- Tests of `B` read alike on related states and carry them to related states. -/
def Alike (M : Model X E Y) (M' : Model X' E Y) (B : Set E) (ρ : X → X' → Prop) : Prop :=
  ∀ e ∈ B, ∀ x x', ρ x x' → M.read e x = M'.read e x' ∧ ρ (M.effect e x) (M'.effect e x')

theorem play_eq_of_alike {M : Model X E Y} {M' : Model X' E Y} {B : Set E} {ρ : X → X' → Prop}
    (h : Alike M M' B ρ) {t : Tree E Y A} (ht : t.UsesOnly B) {x : X} {x' : X'} (hx : ρ x x') :
    (play M t x).1 = (play M' t x').1 ∧ (play M t x).2.1 = (play M' t x').2.1 ∧
      ρ (play M t x).2.2 (play M' t x').2.2 := by
  obtain ⟨h1, h2, a, h3⟩ := play_congr (M := M) (M' := M') (ρ := fun t x x' => t.UsesOnly B ∧ ρ x x')
    (fun e k x x' h' => ⟨(h e h'.1.1 x x' h'.2).1, h'.1.2 _, (h e h'.1.1 x x' h'.2).2⟩) t ⟨ht, hx⟩
  exact ⟨h1, h2, h3.2⟩

theorem usesOnly_univ : ∀ t : Tree E Y A, t.UsesOnly Set.univ
  | .done _ => trivial
  | .ask _ k => ⟨trivial, fun o => usesOnly_univ (k o)⟩

theorem usesOnly_of_within {B : Set E} : ∀ {t : Tree E Y A} {n : ℕ}, t.Within B n → t.UsesOnly B
  | .done _, _, _ => trivial
  | .ask _ _, 0, h => h.elim
  | .ask _ _, _ + 1, h => ⟨h.1, fun o => usesOnly_of_within (h.2 o)⟩

/-! ### In terms of the present names -/

theorem run_congr {M : Model X E Y} {M' : Model X' E Y} {ρ : AdaptivePlans.Tree E Y → X → X' → Prop}
    (step : ∀ e k x x', ρ (.ask e k) x x' →
      M.read e x = M'.read e x' ∧ ρ (k (M.read e x)) (M.effect e x) (M'.effect e x'))
    {t : AdaptivePlans.Tree E Y} {x : X} {x' : X'} (h : ρ t x x') : M.run t x = M'.run t x' := by
  rw [← play_run, ← play_run, (play_congr step t h).1]

theorem asks_congr {X X' E Y : Type} {M : Model X E Y} {M' : Model X' E Y}
    {ρ : AdaptivePlans.Tree E Y → X → X' → Prop}
    (step : ∀ e k x x', ρ (.ask e k) x x' →
      M.read e x = M'.read e x' ∧ ρ (k (M.read e x)) (M.effect e x) (M'.effect e x'))
    {t : AdaptivePlans.Tree E Y} {x : X} {x' : X'} (h : ρ t x x') : M.asks t x = M'.asks t x' := by
  rw [← play_asks, ← play_asks, (play_congr step t h).1]

/-! ## Settling a question about what the tests started from -/

variable {Θ : Type*}

/-- In each case `θ` of `Γ`, with the subject in state `s θ`, performing `t` ends with a response acceptable for `θ`. -/
def Solves (M : Model X E Y) (R : Θ → A → Prop) (s : Θ → X) (Γ : Set Θ) (t : Tree E Y A) : Prop :=
  ∀ θ ∈ Γ, R θ (play M t (s θ)).2.1

variable {M : Model X E Y} {R : Θ → A → Prop} {s : Θ → X} {Γ Δ : Set Θ} {B : Set E}

theorem solves_ask_iff {e : E} {k : Y → Tree E Y A} :
    Solves M R s Γ (.ask e k) ↔ ∀ o, Solves M R (M.effect e ∘ s) {θ ∈ Γ | M.read e (s θ) = o} (k o) :=
  ⟨fun h o θ ⟨hθ, ho⟩ => by subst ho; exact h θ hθ, fun h θ hθ => h _ θ ⟨hθ, rfl⟩⟩

/-- **A strategy limited to `B` settles only if each part that `B` cannot tell apart, now or after its own effects, has
a common acceptable response.** No bound on the length, no finiteness. -/
theorem exists_common_of_solves {ρ : X → X → Prop} (h : Alike M M B ρ) {t : Tree E Y A} (ht : t.UsesOnly B)
    (hs : Solves M R s Γ t) (hΔ : Δ ⊆ Γ) {θ₀ : Θ} (hρ : ∀ θ ∈ Δ, ρ (s θ) (s θ₀)) : ∃ a, ∀ θ ∈ Δ, R θ a :=
  ⟨_, fun θ hθ => (play_eq_of_alike h ht (hρ θ hθ)).2.1 ▸ hs θ (hΔ hθ)⟩

/-- Some strategy with tests from `B`, at most `n` on each branch, settles. -/
def Solvable (M : Model X E Y) (R : Θ → A → Prop) (s : Θ → X) (B : Set E) (n : ℕ) (Γ : Set Θ) : Prop :=
  ∃ t : Tree E Y A, t.Within B n ∧ Solves M R s Γ t

theorem Solvable.mono {n : ℕ} (h : Solvable M R s B n Γ) (hΔ : Δ ⊆ Γ) : Solvable M R s B n Δ :=
  h.imp fun _ h => ⟨h.1, fun θ hθ => h.2 θ (hΔ hθ)⟩

theorem solvable_zero_iff : Solvable M R s B 0 Γ ↔ ∃ a, ∀ θ ∈ Γ, R θ a := by
  constructor
  · rintro ⟨_ | _, hw, hs⟩
    exacts [⟨_, hs⟩, hw.elim]
  · exact fun ⟨a, ha⟩ => ⟨.done a, trivial, ha⟩

theorem solvable_succ_iff {n : ℕ} : Solvable M R s B (n + 1) Γ ↔ (∃ a, ∀ θ ∈ Γ, R θ a) ∨
    ∃ e ∈ B, ∀ o, Solvable M R (M.effect e ∘ s) B n {θ ∈ Γ | M.read e (s θ) = o} := by
  constructor
  · rintro ⟨_ | ⟨e, k⟩, hw, hs⟩
    · exact .inl ⟨_, hs⟩
    · exact .inr ⟨e, hw.1, fun o => ⟨k o, hw.2 o, solves_ask_iff.1 hs o⟩⟩
  · rintro (⟨a, ha⟩ | ⟨e, he, h⟩)
    · exact ⟨.done a, trivial, ha⟩
    · choose k hk using h
      exact ⟨.ask e k, ⟨he, fun o => (hk o).1⟩, solves_ask_iff.2 fun o => (hk o).2⟩

theorem Solvable.of_le {m n : ℕ} (hmn : m ≤ n) (h : Solvable M R s B m Γ) : Solvable M R s B n Γ := by
  induction n generalizing m s Γ with
  | zero => exact Nat.le_zero.1 hmn ▸ h
  | succ n ih =>
    cases m with
    | zero => exact solvable_succ_iff.2 (.inl (solvable_zero_iff.1 h))
    | succ m =>
      exact solvable_succ_iff.2 ((solvable_succ_iff.1 h).imp_right fun ⟨e, he, h⟩ =>
        ⟨e, he, fun o => ih (Nat.le_of_succ_le_succ hmn) (h o)⟩)

/-- **Sequence.** If `k` readings settle `Q`, and from every state that at most `k` tests of `B` can leave `n` further
readings settle `R` among the cases where one response to `Q` is acceptable, then `n + k` readings settle `R`. -/
theorem Solvable.seq {C : Type*} {Q : Θ → C → Prop} {n k : ℕ} (hQ : Solvable M Q s B k Γ)
    (h : ∀ w : List E, w.length ≤ k → (∀ e ∈ w, e ∈ B) → ∀ c,
      Solvable M R (M.final w ∘ s) B n {θ ∈ Γ | Q θ c}) : Solvable M R s B (n + k) Γ := by
  induction k generalizing s Γ with
  | zero =>
    obtain ⟨c, hc⟩ := solvable_zero_iff.1 hQ
    exact (h [] le_rfl (by simp) c).mono fun θ hθ => ⟨hθ, hc θ hθ⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ | ⟨e, he, hc⟩ := solvable_succ_iff.1 hQ
    · exact ((h [] (Nat.zero_le _) (by simp) c).mono fun θ hθ => ⟨hθ, hc θ hθ⟩).of_le (Nat.le_add_right ..)
    · exact solvable_succ_iff.2 (.inr ⟨e, he, fun o => ih (hc o) fun w hw hB c =>
        (h (e :: w) (by simpa using hw) (by simpa [he] using hB) c).mono fun θ hθ => ⟨hθ.1.1, hθ.2⟩⟩)

/-! ## Strategies that only collect readings -/

section Label
open Inquiry.Resolution

/-- Answer `f` of the readings where `t` stops. -/
def label : AdaptivePlans.Tree E Y → (List Y → A) → Tree E Y A
  | .done _, f => .done (f [])
  | .ask e k, f => .ask e fun y => label (k y) fun ys => f (y :: ys)

theorem play_label (M : Model X E Y) (t : AdaptivePlans.Tree E Y) (f : List Y → A) (x : X) :
    (play M (label t f) x).2.1 = f (M.run t x) := by
  induction t generalizing f x with
  | done => rfl
  | ask e k ih => exact ih _ _ _

/-- **Collecting and answering.** A strategy that only collects readings can be given answers that settle `R` exactly
when all the cases with the same readings have a common acceptable response.  Fixed lists are `t = preset w`. -/
theorem exists_label_solves_iff [Nonempty A] {t : AdaptivePlans.Tree E Y} : (∃ f, Solves M R s Γ (label t f)) ↔
    ∀ θ₀ ∈ Γ, ∃ a, ∀ θ ∈ Γ, M.run t (s θ) = M.run t (s θ₀) → R θ a := by
  classical
  constructor
  · rintro ⟨f, hf⟩ θ₀ _
    exact ⟨f (M.run t (s θ₀)), fun θ hθ h => h ▸ play_label M t f (s θ) ▸ hf θ hθ⟩
  · intro h
    choose! a ha using h
    refine ⟨fun ys => if hy : ∃ θ ∈ Γ, M.run t (s θ) = ys then a hy.choose else Classical.arbitrary A, fun θ hθ => ?_⟩
    have hy : ∃ θ' ∈ Γ, M.run t (s θ') = M.run t (s θ) := ⟨θ, hθ, rfl⟩
    rw [play_label, dite_eq_left hy]
    exact ha _ hy.choose_spec.1 θ hθ hy.choose_spec.2.symm

/-- Forget the answers. -/
def bare : Tree E Y A → AdaptivePlans.Tree E Y
  | .done _ => .done ()
  | .ask e k => .ask e fun y => bare (k y)

theorem answer_eq_of_run_bare {t : Tree E Y A} {x y : X} (h : M.run (bare t) x = M.run (bare t) y) :
    (play M t x).2.1 = (play M t y).2.1 :=
  (play_congr (ρ := fun t x y => M.run (bare t) x = M.run (bare t) y)
    (fun e k x y h => ⟨(List.cons.inj h).1, by
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rwa [← h1] at h2⟩) t h).2.1

/-- `AdaptivePlans.Model.adaptive`, for a question with one answer, is settling by an answering strategy. -/
theorem adaptive_iff_exists_solves {Z : Type*} [Nonempty Z] (F : X → Prop) (q : X → Z) :
    M.adaptive (AdaptivePlans.disagreements F q) ↔ ∃ t : Tree E Y Z, Solves M (fun x z => q x = z) id {x | F x} t := by
  constructor
  · rintro ⟨t, ht⟩
    rw [AdaptivePlans.separates_iff_resolves] at ht
    obtain ⟨f, hf⟩ := (exists_label_solves_iff (M := M) (R := fun x z => q x = z) (s := id) (Γ := {x | F x}) (t := t)).2
      fun x₀ hx₀ => ⟨q x₀, fun x hx h => ht x x₀ hx hx₀ h⟩
    exact ⟨_, hf⟩
  · rintro ⟨t, ht⟩
    refine ⟨bare t, (AdaptivePlans.separates_iff_resolves _ _ _).2 fun x x' hx hx' h => ?_⟩
    exact (ht x hx).trans ((answer_eq_of_run_bare h).trans (ht x' hx').symm)
end Label

/-! ## The undisturbed theory is the case of tests that change nothing -/

section Static
open Cascade.Settling
variable {X₀ Y₀ ι O : Type} (R₀ : X₀ → Y₀ → Prop) (t : ι → X₀ → O)

theorem settles_iff_solves (σ : Tree ι O Y₀) (Γ : Set X₀) :
    settles R₀ t σ Γ ↔ Solves (still t) R₀ id Γ σ := by
  rw [settles_iff_run]
  exact forall₂_congr fun x _ => by rw [← play_still_run]; rfl

theorem settleable_iff_solvable (B : Set ι) (n : ℕ) (Γ : Set X₀) :
    Settleable R₀ t B n Γ ↔ Solvable (still t) R₀ id B n Γ :=
  exists_congr fun σ => and_congr_right fun _ => settles_iff_solves R₀ t σ Γ

theorem final_still (w : List ι) (x : X₀) : (still t).final w x = x := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

/-- `Settling.settleable_add`, from `Solvable.seq`. -/
example {Z : Type} {Q : X₀ → Z → Prop} {B : Set ι} {n k : ℕ} {Γ : Set X₀} (hQ : Settleable Q t B k Γ)
    (h : ∀ z, Settleable R₀ t B n {x ∈ Γ | Q x z}) : Settleable R₀ t B (n + k) Γ := by
  simp only [settleable_iff_solvable] at *
  refine hQ.seq fun w _ _ z => ?_
  rw [show (still t).final w = id from funext (final_still t w)]
  exact h z
end Static
end C3

#print axioms C3.play_congr
#print axioms C3.exists_common_of_solves
#print axioms C3.Solvable.seq
#print axioms C3.settleable_iff_solvable
#print axioms C3.exists_label_solves_iff
#print axioms C3.adaptive_iff_exists_solves
