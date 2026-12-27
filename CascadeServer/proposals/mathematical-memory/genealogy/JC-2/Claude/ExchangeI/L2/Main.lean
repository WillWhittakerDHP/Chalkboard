import Mathlib

/-! # Regret: when can an inquiry never spoil a later question about the original situation? -/

namespace Regret

/-- A test `t` in situation `s` reports `rep t s` and leaves the situation `nxt t s`. -/
structure Sys (S T R : Type) where
  rep : T → S → R
  nxt : T → S → S

/-- Adaptive finite-depth inquiries returning an answer. -/
inductive Strat (T R A : Type) where
  | ret : A → Strat T R A
  | ask : T → (R → Strat T R A) → Strat T R A

variable {S T R A B C : Type}

namespace Strat
def bind : Strat T R A → (A → Strat T R B) → Strat T R B
  | ret a, k => k a
  | ask t c, k => ask t fun r => (c r).bind k

/-- Forget the answer, remember every report. -/
def log : Strat T R A → Strat T R (List R)
  | ret _ => ret []
  | ask t c => ask t fun r => (c r).log.bind fun l => ret (r :: l)

/-- A fixed (non-adaptive) word of tests. -/
def word : List T → Strat T R (List R)
  | [] => ret []
  | t :: w => ask t fun r => (word w).bind fun l => ret (r :: l)

theorem bind_assoc (σ : Strat T R A) (k : A → Strat T R B) (l : B → Strat T R C) :
    (σ.bind k).bind l = σ.bind fun a => (k a).bind l := by
  induction σ with
  | ret a => rfl
  | ask t c ih => simp only [bind]; congr 1; funext r; exact ih r
end Strat
open Strat

namespace Sys
variable (M : Sys S T R)

def eval : Strat T R A → S → A
  | .ret a, _ => a
  | .ask t c, s => eval (c (M.rep t s)) (M.nxt t s)

/-- The situation left behind. -/
def fin : Strat T R A → S → S
  | .ret _, s => s
  | .ask t c, s => fin (c (M.rep t s)) (M.nxt t s)

def out (w : List T) (s : S) : List R := M.eval (word w) s
def go : List T → S → S
  | [], s => s
  | t :: w, s => go w (M.nxt t s)

theorem eval_bind (σ : Strat T R A) (k : A → Strat T R B) (s : S) :
    M.eval (σ.bind k) s = M.eval (k (M.eval σ s)) (M.fin σ s) := by
  induction σ generalizing s with
  | ret a => rfl
  | ask t c ih => exact ih _ _

@[simp] theorem out_nil (s : S) : M.out [] s = [] := rfl
@[simp] theorem out_cons (t : T) (w : List T) (s : S) :
    M.out (t :: w) s = M.rep t s :: M.out w (M.nxt t s) := by
  simp [out, word, eval, eval_bind]

theorem out_append (u v : List T) (s : S) :
    M.out (u ++ v) s = M.out u s ++ M.out v (M.go u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons t u ih => simp [ih, go]

theorem out_append_eq {u v : List T} {a b : S} :
    M.out (u ++ v) a = M.out (u ++ v) b ↔
      M.out u a = M.out u b ∧ M.out v (M.go u a) = M.out v (M.go u b) := by
  have len : ∀ (w : List T) (s : S), (M.out w s).length = w.length := by
    intro w; induction w with
    | nil => intro s; rfl
    | cons t w ih => intro s; simp [ih]
  rw [out_append, out_append]
  exact ⟨fun h => List.append_inj h (by simp [len]), fun h => by rw [h.1, h.2]⟩

/-- No word of tests tells `a` from `b`. -/
def Same (a b : S) : Prop := ∀ w, M.out w a = M.out w b

variable {M}
theorem Same.symm {a b : S} (h : M.Same a b) : M.Same b a := fun w => (h w).symm
theorem Same.trans {a b c : S} (h : M.Same a b) (k : M.Same b c) : M.Same a c :=
  fun w => (h w).trans (k w)
theorem Same.rep {a b : S} (h : M.Same a b) (t : T) : M.rep t a = M.rep t b := by
  simpa using h [t]
theorem Same.nxt {a b : S} (h : M.Same a b) (t : T) : M.Same (M.nxt t a) (M.nxt t b) := by
  intro w; have := h (t :: w); simp at this; exact this.2
theorem Same.go {a b : S} (h : M.Same a b) (w : List T) : M.Same (M.go w a) (M.go w b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons t w ih => exact ih (h.nxt t)
/-- Adaptivity cannot separate what words do not. -/
theorem Same.eval {a b : S} (h : M.Same a b) (σ : Strat T R A) : M.eval σ a = M.eval σ b := by
  induction σ generalizing a b with
  | ret x => rfl
  | ask t c ih => simp only [Sys.eval]; rw [h.rep t]; exact ih _ (h.nxt t)
variable (M)

/-! ## Questions about the ORIGINAL situation, on a promise `P` -/

def Solvable (Q : S → A → Prop) (P : Set S) : Prop :=
  ∃ σ : Strat T R A, ∀ s ∈ P, Q s (M.eval σ s)

/-- `Q` can still be settled once `σ` has been carried out and its reports kept. -/
def SolvableAfter (σ : Strat T R B) (Q : S → A → Prop) (P : Set S) : Prop :=
  ∃ k : List R → Strat T R A, ∀ s ∈ P, Q s (M.eval (σ.log.bind k) s)

def both (Q : S → A → Prop) (Q' : S → B → Prop) : S → A × B → Prop :=
  fun s x => Q s x.1 ∧ Q' s x.2
def either (Q : S → A → Prop) (Q' : S → B → Prop) : S → A ⊕ B → Prop :=
  fun s x => Sum.elim (Q s) (Q' s) x

/-- A test loses nothing: what it conflates, no words could tell apart beforehand. -/
def Lossless : Prop :=
  ∀ t a b, M.rep t a = M.rep t b → M.Same (M.nxt t a) (M.nxt t b) → M.Same a b

variable {M}

theorem Lossless.go (h : M.Lossless) (w : List T) {a b : S} (o : M.out w a = M.out w b)
    (e : M.Same (M.go w a) (M.go w b)) : M.Same a b := by
  induction w generalizing a b with
  | nil => exact e
  | cons t w ih => simp at o; exact h t a b o.1 (ih o.2 e)

theorem Lossless.fin (h : M.Lossless) (σ : Strat T R B) {a b : S}
    (o : M.eval σ.log a = M.eval σ.log b)
    (e : M.Same (M.fin σ.log a) (M.fin σ.log b)) : M.Same a b := by
  induction σ generalizing a b with
  | ret x => exact e
  | ask t c ih =>
    have fb : ∀ (σ : Strat T R (List R)) (r : R) (s : S),
        M.fin (σ.bind fun l => .ret (r :: l)) s = M.fin σ s := by
      intro σ r; induction σ with
      | ret x => intro s; rfl
      | ask t c ih => intro s; exact ih _ _
    simp only [Strat.log, Sys.eval, Sys.fin, eval_bind, fb] at o e
    obtain ⟨o1, o2⟩ := List.cons.inj o
    rw [← o1] at o2 e
    exact h t a b o1 (ih _ o2 e)

/-- MASTER WORD. In a lossless system, any word `u` already performed extends to one fixed word
that tells apart everything in the finite promise that could ever be told apart. -/
theorem Lossless.master (h : M.Lossless) {P : Set S} (hP : P.Finite) (u : List T) :
    ∃ v, ∀ a ∈ P, ∀ b ∈ P, M.out (u ++ v) a = M.out (u ++ v) b → M.Same a b := by
  have key : ∀ L : List (S × S), ∃ v, ∀ p ∈ L,
      M.out (u ++ v) p.1 = M.out (u ++ v) p.2 → M.Same p.1 p.2 := by
    intro L; induction L with
    | nil => exact ⟨[], by simp⟩
    | cons p L ih =>
      obtain ⟨v, hv⟩ := ih
      by_cases e : M.Same (M.go (u ++ v) p.1) (M.go (u ++ v) p.2)
      · refine ⟨v, fun q hq o => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h.go _ o e
        · exact hv q hq o
      · simp only [Same, not_forall] at e
        obtain ⟨x, hx⟩ := e
        refine ⟨v ++ x, fun q hq o => ?_⟩
        rw [← List.append_assoc, out_append_eq] at o
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd o.2 hx
        · exact hv q hq o.1
  obtain ⟨v, hv⟩ := key (hP.prod hP).toFinset.toList
  exact ⟨v, fun a ha b hb => hv (a, b) (by simp [ha, hb])⟩

/-- Class criterion: a strategy exists iff acceptable answers are common to each class. -/
theorem Lossless.solvable_iff (h : M.Lossless) [Nonempty A] {P : Set S} (hP : P.Finite)
    (Q : S → A → Prop) :
    M.Solvable Q P ↔ ∀ s ∈ P, ∃ x, ∀ s' ∈ P, M.Same s s' → Q s' x := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ s _
    exact ⟨M.eval σ s, fun s' hs' e => by rw [e.eval σ]; exact hσ s' hs'⟩
  · intro hc
    obtain ⟨w, hw⟩ := h.master hP []
    choose! f hf using hc
    let g : List R → A := fun l =>
      if H : ∃ s ∈ P, M.out w s = l then f H.choose else Classical.arbitrary A
    refine ⟨(word w).bind fun l => .ret (g l), fun s hs => ?_⟩
    have H : ∃ s' ∈ P, M.out w s' = M.out w s := ⟨s, hs, rfl⟩
    have e : M.eval ((word w).bind fun l => .ret (g l)) s = f H.choose := by
      rw [eval_bind]; change g (M.out w s) = _; simp only [g, dite_eq_left H]
    rw [e]
    exact hf _ H.choose_spec.1 s hs (hw _ H.choose_spec.1 _ hs H.choose_spec.2)

/-- NO REGRET. Losslessness, a condition on single tests and pairs of situations, is exactly the
condition that no adaptive inquiry ever spoils a question that was solvable beforehand. -/
theorem lossless_iff_no_regret :
    M.Lossless ↔ ∀ (P : Set S), P.Finite → ∀ (A : Type) (Q : S → A → Prop), M.Solvable Q P →
      ∀ (B : Type) (σ : Strat T R B), M.SolvableAfter σ Q P := by
  classical
  constructor
  · rintro h P hP A Q ⟨τ, hτ⟩ B σ
    by_cases hne : P.Nonempty
    swap
    · exact ⟨fun _ => τ, fun s hs => absurd ⟨s, hs⟩ hne⟩
    obtain ⟨s0, _⟩ := hne
    obtain ⟨w, hw⟩ := h.master (hP.image (M.fin σ.log)) []
    let g : List R → List R → A := fun l m =>
      if H : ∃ s ∈ P, M.eval σ.log s = l ∧ M.out w (M.fin σ.log s) = m
        then M.eval τ H.choose else M.eval τ s0
    refine ⟨fun l => (word w).bind fun m => .ret (g l m), fun s hs => ?_⟩
    have H : ∃ s' ∈ P, M.eval σ.log s' = M.eval σ.log s ∧
        M.out w (M.fin σ.log s') = M.out w (M.fin σ.log s) := ⟨s, hs, rfl, rfl⟩
    have e : M.eval (σ.log.bind fun l => (word w).bind fun m => .ret (g l m)) s
        = M.eval τ H.choose := by
      rw [eval_bind, eval_bind]
      change g (M.eval σ.log s) (M.out w (M.fin σ.log s)) = _
      simp only [g, dite_eq_left H]
    obtain ⟨h1, h2, h3⟩ := H.choose_spec
    rw [e, (h.fin σ h2 (hw _ ⟨_, h1, rfl⟩ _ ⟨s, hs, rfl⟩ h3)).eval τ]
    exact hτ s hs
  · intro h t a b r e w
    obtain ⟨k, hk⟩ := h {a, b} (by simp) (List R) (fun s x => x = M.out w s)
      ⟨word w, fun s _ => rfl⟩ Unit (.ask t fun _ => .ret ())
    have ha := hk a (by simp)
    have hb := hk b (by simp)
    simp only [Strat.log, Strat.bind, Sys.eval] at ha hb
    rw [← ha, ← hb, r]; exact e.eval _

/-- A single inquiry that settles everything settleable on `P`. -/
def Master (M : Sys S T R) (P : Set S) : Prop :=
  ∃ (B : Type) (σ : Strat T R B), ∀ a ∈ P, ∀ b ∈ P, M.eval σ a = M.eval σ b → M.Same a b
def FreeConj (M : Sys S T R) (P : Set S) : Prop :=
  ∀ (A B : Type) (Q : S → A → Prop) (Q' : S → B → Prop),
    M.Solvable Q P → M.Solvable Q' P → M.Solvable (both Q Q') P

/-- Conjunction is free on `P` exactly when a master inquiry exists; no hypothesis on tests. -/
theorem freeConj_iff_master {P : Set S} (hP : P.Finite) : M.FreeConj P ↔ M.Master P := by
  classical
  constructor
  · intro h
    have key : ∀ L : List (S × S), ∃ (B : Type) (σ : Strat T R B), ∀ p ∈ L, p.1 ∈ P → p.2 ∈ P →
        M.eval σ p.1 = M.eval σ p.2 → M.Same p.1 p.2 := by
      intro L; induction L with
      | nil => exact ⟨Unit, .ret (), by simp⟩
      | cons p L ih =>
        obtain ⟨B, σ, hσ⟩ := ih
        by_cases e : M.Same p.1 p.2
        · refine ⟨B, σ, fun q hq h1 h2 o => ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact e
          · exact hσ q hq h1 h2 o
        · simp only [Same, not_forall] at e
          obtain ⟨w, hw⟩ := e
          obtain ⟨τ, hτ⟩ := h B (List R) (fun s x => x = M.eval σ s) (fun s x => x = M.out w s)
            ⟨σ, fun _ _ => rfl⟩ ⟨word w, fun _ _ => rfl⟩
          refine ⟨_, τ, fun q hq h1 h2 o => ?_⟩
          have h1' := hτ _ h1
          have h2' := hτ _ h2
          simp only [both] at h1' h2'
          rcases List.mem_cons.1 hq with rfl | hq
          · exact absurd (by rw [← h1'.2, ← h2'.2, o]) hw
          · exact hσ q hq h1 h2 (by rw [← h1'.1, ← h2'.1, o])
    obtain ⟨B, σ, hσ⟩ := key (hP.prod hP).toFinset.toList
    exact ⟨B, σ, fun a ha b hb => hσ (a, b) (by simp [ha, hb]) ha hb⟩
  · rintro ⟨C, σ, hσ⟩ A B Q Q' ⟨τ, hτ⟩ ⟨τ', hτ'⟩
    by_cases hne : P.Nonempty
    swap
    · exact ⟨τ.bind fun a => τ'.bind fun b => .ret (a, b), fun s hs => absurd ⟨s, hs⟩ hne⟩
    obtain ⟨s0, _⟩ := hne
    let g : C → A × B := fun c =>
      if H : ∃ s ∈ P, M.eval σ s = c then (M.eval τ H.choose, M.eval τ' H.choose)
      else (M.eval τ s0, M.eval τ' s0)
    refine ⟨σ.bind fun c => .ret (g c), fun s hs => ?_⟩
    have H : ∃ s' ∈ P, M.eval σ s' = M.eval σ s := ⟨s, hs, rfl⟩
    have e : M.eval (σ.bind fun c => .ret (g c)) s = (M.eval τ H.choose, M.eval τ' H.choose) := by
      rw [eval_bind]; change g (M.eval σ s) = _; simp only [g, dite_eq_left H]
    have q := hσ _ H.choose_spec.1 _ hs H.choose_spec.2
    rw [e, q.eval τ, q.eval τ']
    exact ⟨hτ s hs, hτ' s hs⟩

theorem Lossless.freeConj (h : M.Lossless) {P : Set S} (hP : P.Finite) : M.FreeConj P := by
  obtain ⟨w, hw⟩ := h.master hP []
  exact (freeConj_iff_master hP).2 ⟨_, word w, hw⟩

/-- In a lossless system a question with one right answer is solvable as soon as it is solvable
on every pair. -/
theorem Lossless.pairwise (h : M.Lossless) [Nonempty A] {P : Set S} (hP : P.Finite) (q : S → A)
    (h2 : ∀ a ∈ P, ∀ b ∈ P, M.Solvable (fun s x => x = q s) {a, b}) :
    M.Solvable (fun s x => x = q s) P := by
  obtain rfl | hne := P.eq_empty_or_nonempty
  · exact ⟨.ret (Classical.arbitrary A), by simp⟩
  refine (h.solvable_iff hP _).2 fun s hs => ⟨q s, fun s' hs' e => ?_⟩
  obtain ⟨σ, hσ⟩ := h2 s hs s' hs'
  have h1 := hσ s (by simp)
  have h2 := hσ s' (by simp)
  simp only at h1 h2
  rw [← h1, ← h2]; exact e.eval σ

/-- Injective dynamics on finitely many situations is lossless, however violent it looks. -/
theorem lossless_of_injective [Finite S] (h : ∀ t, Function.Injective (M.nxt t)) :
    M.Lossless := by
  intro t a b _ e
  let p : Equiv.Perm S := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h t))
  obtain ⟨n, hn, hp⟩ := (isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite p))
  have go_rep : ∀ m s, M.go (List.replicate m t) s = (p ^ m) s := by
    intro m; induction m with
    | zero => intro s; rfl
    | succ m ih => intro s; rw [List.replicate_succ, pow_succ]; exact ih _
  have back : ∀ s, M.go (List.replicate (n - 1) t) (M.nxt t s) = s := by
    intro s
    have : M.go (List.replicate n t) s = s := by rw [go_rep, hp]; rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact this
  have := e.go (List.replicate (n - 1) t)
  rwa [back, back] at this

/-- Retrodiction: losslessness says that, given the reports, knowing where one now is and knowing
where one started are the same knowledge. -/
theorem lossless_iff_retrodict :
    M.Lossless ↔ ∀ w a b, M.out w a = M.out w b →
      (M.Same (M.go w a) (M.go w b) ↔ M.Same a b) := by
  constructor
  · exact fun h w a b o => ⟨h.go w o, fun e => e.go w⟩
  · intro h t a b r e
    exact (h [t] a b (by simp [r])).1 e

/-! ## Laws: alternatives, restriction, iteration, and maps between inquiries -/

theorem Solvable.either_left {Q : S → A → Prop} {Q' : S → B → Prop} {P : Set S}
    (h : M.Solvable Q P) : M.Solvable (either Q Q') P := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.bind fun a => .ret (.inl a), fun s hs => by rw [eval_bind]; exact hσ s hs⟩

theorem Solvable.mono {Q : S → A → Prop} {P P' : Set S} (h : M.Solvable Q P) (i : P' ⊆ P) :
    M.Solvable Q P' := h.imp fun _ hσ s hs => hσ s (i hs)

variable (M) in
/-- Iteration: whole words of tests taken as single tests. -/
def iter : Sys S (List T) (List R) := ⟨M.out, M.go⟩

theorem iter_same {a b : S} : M.iter.Same a b ↔ M.Same a b := by
  constructor
  · exact fun h w => h.rep w
  · intro h W
    induction W generalizing a b with
    | nil => rfl
    | cons w W ih =>
      rw [out_cons, out_cons]; exact congrArg₂ _ (h w) (ih (h.go w))

theorem iter_lossless : M.iter.Lossless ↔ M.Lossless := by
  constructor
  · intro h t a b r e
    exact iter_same.1 (h [t] a b (by simp [iter, r]) (iter_same.2 e))
  · intro h w a b r e
    exact iter_same.2 (h.go w r (iter_same.1 e))

/-- `M` implements `N`: situations forward, tests backward, reports decoded. -/
structure Hom {S' T' R' : Type} (M : Sys S T R) (N : Sys S' T' R') where
  f : S → S'
  g : T' → T
  h : T' → R → R'
  rep : ∀ t s, h t (M.rep (g t) s) = N.rep t (f s)
  nxt : ∀ t s, f (M.nxt (g t) s) = N.nxt t (f s)

namespace Hom
variable {S' T' R' S'' T'' R'' : Type} {N : Sys S' T' R'} {K : Sys S'' T'' R''}

def id (M : Sys S T R) : Hom M M :=
  ⟨fun s => s, fun t => t, fun _ r => r, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (φ : Hom M N) (ψ : Hom N K) : Hom M K where
  f := ψ.f ∘ φ.f
  g := φ.g ∘ ψ.g
  h := fun t r => ψ.h t (φ.h (ψ.g t) r)
  rep := fun t s => by simp [φ.rep, ψ.rep]
  nxt := fun t s => by simp [φ.nxt, ψ.nxt]

def pull (φ : Hom M N) : Strat T' R' A → Strat T R A
  | .ret a => .ret a
  | .ask t c => .ask (φ.g t) fun r => pull φ (c (φ.h t r))

theorem eval_pull (φ : Hom M N) (σ : Strat T' R' A) (s : S) :
    M.eval (φ.pull σ) s = N.eval σ (φ.f s) := by
  induction σ generalizing s with
  | ret a => rfl
  | ask t c ih => simp only [pull, Sys.eval]; rw [ih, φ.rep, φ.nxt]

theorem pull_bind (φ : Hom M N) (σ : Strat T' R' A) (k : A → Strat T' R' B) :
    φ.pull (σ.bind k) = (φ.pull σ).bind fun a => φ.pull (k a) := by
  induction σ with
  | ret a => rfl
  | ask t c ih => simp only [pull, Strat.bind]; congr 1; funext r; exact ih _

theorem pull_comp (φ : Hom M N) (ψ : Hom N K) (σ : Strat T'' R'' A) :
    (φ.comp ψ).pull σ = φ.pull (ψ.pull σ) := by
  induction σ with
  | ret a => rfl
  | ask t c ih => simp only [pull, comp, Function.comp]; congr 1; funext r; exact ih _

theorem solvable (φ : Hom M N) {Q : S' → A → Prop} {P : Set S'} (h : N.Solvable Q P) :
    M.Solvable (fun s => Q (φ.f s)) (φ.f ⁻¹' P) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨φ.pull σ, fun s hs => by rw [φ.eval_pull]; exact hσ _ hs⟩

theorem same (φ : Hom M N) {a b : S} (h : M.Same a b) : N.Same (φ.f a) (φ.f b) := by
  intro w
  have := h.eval (φ.pull (word w))
  rwa [φ.eval_pull, φ.eval_pull] at this
end Hom

variable (M) in
/-- Keep only the tests named by `g`. -/
def restrict {T' : Type} (g : T' → T) : Sys S T' R := ⟨fun t => M.rep (g t), fun t => M.nxt (g t)⟩
def restrictHom {T' : Type} (g : T' → T) : Hom M (M.restrict g) :=
  ⟨fun s => s, g, fun _ r => r, fun _ _ => rfl, fun _ _ => rfl⟩
end Sys
open Sys

/-! ## Separating examples -/

/-- One shot: test `j` names the situation, except that it mistakes `j` for `j+1`; then all is
destroyed (`none`). -/
def oneShot (n : ℕ) : Sys (Option (Fin (n+2))) (Fin (n+2)) (Option (Fin (n+2))) where
  rep j s := s.map fun x => if x = j then j + 1 else x
  nxt _ _ := none

/-- NO FINITE LOCALITY. "Which situation is it?" is solvable on every proper part of the live
situations and unsolvable on the whole, for every size. -/
theorem oneShot_not_local (n : ℕ) :
    (∀ P ⊂ Set.range (some : Fin (n+2) → _), (oneShot n).Solvable (fun s x => s = some x) P) ∧
    ¬ (oneShot n).Solvable (fun s x => s = some x) (Set.range (some : Fin (n+2) → _)) := by
  constructor
  · intro P hP
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Set.exists_of_ssubset hP
    refine ⟨.ask j fun r => .ret (r.getD 0), fun s hs => ?_⟩
    obtain ⟨x, rfl⟩ := hP.1 hs
    have : x ≠ j := by rintro rfl; exact hj hs
    simp [Sys.eval, oneShot, this]
  · rintro ⟨σ, hσ⟩
    cases σ with
    | ret a =>
      have h0 := hσ (some 0) ⟨_, rfl⟩
      have h1 := hσ (some 1) ⟨_, rfl⟩
      simp only [Sys.eval] at h0 h1
      rw [← h1] at h0; simp at h0
    | ask j c =>
      have h0 := hσ (some j) ⟨_, rfl⟩
      have h1 := hσ (some (j+1)) ⟨_, rfl⟩
      simp [Sys.eval, oneShot] at h0 h1
      rw [← h1] at h0; simp at h0

/-- So conjunction is not free there. -/
theorem oneShot_not_freeConj : ¬ (oneShot 1).FreeConj (Set.range some) := by
  intro h
  obtain ⟨B, σ, hσ⟩ := (freeConj_iff_master (Set.finite_range _)).1 h
  cases σ with
  | ret a =>
    have := hσ (some 0) ⟨_, rfl⟩ (some 1) ⟨_, rfl⟩ rfl [2]
    simp [oneShot] at this
  | ask j c =>
    have := hσ (some j) ⟨_, rfl⟩ (some (j+1)) ⟨_, rfl⟩ (by simp [Sys.eval, oneShot]) [j+1]
    simp [oneShot] at this
    exact absurd this (by clear * -; revert j; decide)

/-- Look reveals everything and destroys; kill silently destroys. -/
def kill : Sys (Option Bool) Bool (Option Bool) where
  rep t s := if t then none else s
  nxt _ _ := none

theorem kill_master : kill.Master Set.univ :=
  ⟨_, .ask false fun r => .ret r, fun a _ b _ h => by
    have : a = b := h
    subst this; exact fun _ => rfl⟩
theorem kill_not_lossless : ¬ kill.Lossless := by
  intro h
  have := h true (some true) (some false) rfl (fun _ => rfl) [false]
  simp [kill] at this
/-- Removing a test can restore losslessness ... -/
theorem kill_restrict_lossless : (kill.restrict fun _ : Unit => false).Lossless := by
  intro t a b h _
  have : a = b := h
  subst this; exact fun _ => rfl

/-- Situations `(hidden, b)`; tests read, hide, show. -/
def veil : Sys (Bool × Bool) (Fin 3) (Option Bool) where
  rep t s := if t = 0 then (if s.1 then none else some s.2) else some s.1
  nxt t s := if t = 0 then s else if t = 1 then (true, s.2) else (false, s.2)

theorem veil_lossless : veil.Lossless := by
  have inj : ∀ a b, veil.Same a b → a = b := by
    intro a b h
    have h1 := h [1]
    have h2 := h [2, 0]
    simp [veil] at h1 h2
    exact Prod.ext h1 h2.2
  intro t a b r e
  have e := inj _ _ e
  have fact : ∀ t a b, veil.rep t a = veil.rep t b → veil.nxt t a = veil.nxt t b → a = b := by
    unfold veil; decide
  have : a = b := fact t a b r e
  subst this; exact fun _ => rfl
/-- ... and removing a test can destroy it. -/
theorem veil_restrict_not_lossless : ¬ (veil.restrict (Fin.castSucc : Fin 2 → Fin 3)).Lossless := by
  intro h
  have key : ∀ w, (veil.restrict (Fin.castSucc : Fin 2 → Fin 3)).out w (true, true)
      = (veil.restrict (Fin.castSucc : Fin 2 → Fin 3)).out w (true, false) := by
    intro w; induction w with
    | nil => rfl
    | cons t w ih => fin_cases t <;> simpa [Sys.restrict, veil] using ih
  have := h 1 (false, true) (false, false) rfl key [0]
  simp [Sys.restrict, veil] at this

/-- Injective but infinite: `true` drifts away silently; `false` reads the bit only at home. -/
def drift : Sys (ℕ × Bool) Bool (Option Bool) where
  rep t s := if t then none else if s.1 = 0 then some s.2 else none
  nxt t s := if t then (s.1 + 1, s.2) else s

theorem drift_injective_not_lossless :
    (∀ t, Function.Injective (drift.nxt t)) ∧ ¬ drift.Lossless := by
  constructor
  · rintro (_ | _) ⟨n, b⟩ ⟨m, c⟩ h <;> simpa [drift] using h
  · intro h
    have key : ∀ w n, drift.out w (n+1, true) = drift.out w (n+1, false) := by
      intro w; induction w with
      | nil => intro n; rfl
      | cons t w ih =>
        intro n; cases t
        · simpa [drift] using ih n
        · simpa [drift] using ih (n+1)
    have := h true (0, true) (0, false) rfl (fun w => key w 0) [false]
    simp [drift] at this

/-- Patience. `(hidden, b, n)`: reading shows `b` if unhidden; if hidden it must be repeated until
the delay `n` has run out. `true` hides, and reports whether it was hidden already. -/
def patience : Sys (Bool × Bool × ℕ) Bool (Option Bool) where
  rep t s := if t then some s.1 else if s.1 = false ∨ s.2.2 = 0 then some s.2.1 else none
  nxt t s := if t then (true, s.2) else if s.1 then (true, s.2.1, s.2.2 - 1) else s

theorem patience_hidden : ∀ (n m : ℕ) (b c : Bool),
    patience.Same (true, b, n) (true, c, m) → b = c ∧ n = m := by
  intro n; induction n with
  | zero =>
    intro m b c h
    have := h.rep false
    by_cases hm : m = 0 <;> simp_all [patience]
  | succ n ih =>
    intro m b c h
    have r := h.rep false
    have e := h.nxt false
    cases m with
    | zero => simp [patience] at r
    | succ m =>
      have := ih m b c (by simpa [patience] using e)
      exact ⟨this.1, by rw [this.2]⟩

theorem patience_lossless : patience.Lossless := by
  rintro t ⟨h, b, n⟩ ⟨h', c, m⟩ r e
  have hh : h = h' := by
    cases t
    · have := e.rep true
      cases h <;> cases h' <;> simp_all [patience]
    · simpa [patience] using r
  subst hh
  have : (h, b, n) = (h, c, m) := by
    cases t
    · cases h
      · have := e
        have q : patience.Same (true, b, n) (true, c, m) := by simpa [patience] using this.nxt true
        obtain ⟨rfl, rfl⟩ := patience_hidden _ _ _ _ q; rfl
      · obtain ⟨rfl, q⟩ := patience_hidden _ _ _ _ (by simpa [patience] using e)
        have : n = m := by
          have r' : (if n = 0 then some b else none) = if m = 0 then some b else none := by
            simpa [patience] using r
          by_cases hn : n = 0 <;> by_cases hm : m = 0
          · omega
          · rw [ite_eq_left hn, ite_eq_right hm] at r'; cases r'
          · rw [ite_eq_right hn, ite_eq_left hm] at r'; cases r'
          · omega
        subst this; rfl
    · obtain ⟨rfl, rfl⟩ := patience_hidden _ _ _ _ (by simpa [patience] using e); rfl
  rw [this]; exact fun _ => rfl

/-- FINITENESS IS NEEDED. On an infinite promise a lossless system can still spoil a question. -/
theorem patience_regret :
    let P : Set (Bool × Bool × ℕ) := {s | s.1 = false}
    let Q : Bool × Bool × ℕ → Bool → Prop := fun s x => x = s.2.1
    patience.Solvable Q P ∧ ¬ patience.SolvableAfter (.ask true fun _ => .ret ()) Q P := by
  constructor
  · refine ⟨.ask false fun r => .ret (r.getD true), ?_⟩
    rintro ⟨h, b, n⟩ (rfl : h = false)
    simp [Sys.eval, patience]
  · rintro ⟨k, hk⟩
    have key : ∀ τ : Strat Bool (Option Bool) Bool, ∃ N, ∀ n ≥ N,
        patience.eval τ (true, true, n) = patience.eval τ (true, false, n) := by
      intro τ; induction τ with
      | ret a => exact ⟨0, fun _ _ => rfl⟩
      | ask t c ih =>
        cases t
        · obtain ⟨N, hN⟩ := ih none
          refine ⟨N + 1, fun n hn => ?_⟩
          have h0 : n ≠ 0 := by omega
          simpa [Sys.eval, patience, h0] using hN (n - 1) (by omega)
        · obtain ⟨N, hN⟩ := ih (some true)
          exact ⟨N, fun n hn => by simpa [Sys.eval, patience] using hN n hn⟩
    obtain ⟨N, hN⟩ := key (k [some false])
    have h1 := hk (false, true, N) rfl
    have h2 := hk (false, false, N) rfl
    simp only [Strat.log, Strat.bind, Sys.eval] at h1 h2
    have := hN N le_rfl
    simp only [patience] at h1 h2 this
    simp at h1 h2 this
    rw [this, h2] at h1; exact absurd h1 (by simp)

/-- Survey, then probe the side the survey names; the wrong probe destroys. -/
def branch : Sys (Option (Bool × Bool × Bool)) (Option Bool) (Option Bool) where
  rep t s := match t, s with
    | none, some (false, c, _) => some c
    | some d, some (true, c, b) => if c = d then some b else none
    | _, _ => none
  nxt t s := match t, s with
    | none, some (_, c, b) => some (true, c, b)
    | _, _ => none

/-- ADAPTIVITY matters exactly outside the lossless world: some strategy identifies all four
situations, no fixed word does (contrast `Lossless.master`). -/
theorem branch_adaptive :
    (branch.Solvable (fun s (x : Bool × Bool) => s = some (false, x.1, x.2))
      {s | ∃ c b, s = some (false, c, b)}) ∧
    ∀ w, ∃ c, branch.out w (some (false, c, true)) = branch.out w (some (false, c, false)) := by
  constructor
  · refine ⟨.ask none fun r => .ask r fun r' => .ret (r.getD true, r'.getD true), ?_⟩
    rintro _ ⟨c, b, rfl⟩
    simp [Sys.eval, branch]
  · have stage : ∀ w, ∃ c, branch.out w (some (true, c, true)) = branch.out w (some (true, c, false)) := by
      intro w; induction w with
      | nil => exact ⟨true, rfl⟩
      | cons t w ih =>
        rcases t with _ | d
        · obtain ⟨c, hc⟩ := ih
          exact ⟨c, by simpa [branch] using hc⟩
        · exact ⟨!d, by simp [branch]⟩
    intro w
    cases w with
    | nil => exact ⟨true, rfl⟩
    | cons t w =>
      rcases t with _ | d
      · obtain ⟨c, hc⟩ := stage w
        exact ⟨c, by simpa [branch] using hc⟩
      · exact ⟨true, by simp [branch]⟩

/-- Alternatives do not split, even with one harmless test: `s.1` is visible, `s.2` is not. -/
def half : Sys (Bool × Bool) Unit Bool := ⟨fun _ s => s.1, fun _ s => s⟩

theorem half_lossless : half.Lossless := fun _ _ _ _ e => e
theorem half_either :
    let Q (c : Bool) : Bool × Bool → Bool → Prop := fun s x => s.1 = c → x = s.2
    half.Solvable (either (Q true) (Q false)) Set.univ ∧ ∀ c, ¬ half.Solvable (Q c) Set.univ := by
  constructor
  · refine ⟨.ask () fun r => .ret (if r then .inr true else .inl true), ?_⟩
    rintro ⟨a, b⟩ _
    cases a <;> simp [Sys.eval, half, either]
  · rintro c ⟨σ, hσ⟩
    have key : half.Same (c, true) (c, false) := by
      intro w; induction w with
      | nil => rfl
      | cons t w ih => simpa [half] using ih
    have h1 := hσ (c, true) trivial rfl
    have h2 := hσ (c, false) trivial rfl
    rw [key.eval σ, h2] at h1; simp at h1

#print axioms Sys.lossless_iff_no_regret
#print axioms Sys.Lossless.master
#print axioms Sys.Lossless.solvable_iff
#print axioms Sys.Lossless.pairwise
#print axioms Sys.freeConj_iff_master
#print axioms Sys.Lossless.freeConj
#print axioms Sys.lossless_of_injective
#print axioms Sys.lossless_iff_retrodict
#print axioms Sys.iter_lossless
#print axioms Sys.Solvable.either_left
#print axioms Sys.Hom.solvable
#print axioms Sys.Hom.pull_bind
#print axioms Sys.Hom.pull_comp
#print axioms Sys.Hom.same
#print axioms oneShot_not_local
#print axioms oneShot_not_freeConj
#print axioms kill_master
#print axioms kill_not_lossless
#print axioms kill_restrict_lossless
#print axioms veil_lossless
#print axioms veil_restrict_not_lossless
#print axioms drift_injective_not_lossless
#print axioms patience_lossless
#print axioms patience_regret
#print axioms branch_adaptive
#print axioms half_either
end Regret
