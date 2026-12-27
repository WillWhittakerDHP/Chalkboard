import B5Shared

/-!
# Rounds: choose, be told, go on

A position `p` allows the choices `acc p`; the choice `i` is answered by some `o` and leads to `next p i o`.  `Win G n p`:
within `n` rounds one can be sure to reach a position in `G`.  `Wins` puts no bound in advance.  Deciding by undisturbed
tests, tests whose availability changes, and tests that alter what they read are three choices of position.
-/

namespace B5
variable {P P' ι ι' O O' X Y : Type*}

def Win (G : P → Prop) (acc : P → Set ι) (next : P → ι → O → P) : ℕ → P → Prop
  | 0, p => G p
  | n + 1, p => G p ∨ ∃ i ∈ acc p, ∀ o, Win G acc next n (next p i o)

inductive Wins (G : P → Prop) (acc : P → Set ι) (next : P → ι → O → P) : P → Prop
  | stop {p} : G p → Wins G acc next p
  | ask {p} (i) : i ∈ acc p → (∀ o, Wins G acc next (next p i o)) → Wins G acc next p

variable {G : P → Prop} {acc : P → Set ι} {next : P → ι → O → P} {n m : ℕ} {p : P}

/-- The comparison lemma: a relation that respects goals and can match choices carries strategies over. -/
theorem Win.sim {G' : P' → Prop} {acc' : P' → Set ι'} {next' : P' → ι' → O' → P'} (r : P → P' → Prop)
    (hG : ∀ p p', r p p' → G p → G' p')
    (hs : ∀ p p', r p p' → ∀ i ∈ acc p, ∃ i' ∈ acc' p', ∀ o', ∃ o, r (next p i o) (next' p' i' o'))
    {p' : P'} (hr : r p p') (hn : n ≤ m) (h : Win G acc next n p) : Win G' acc' next' m p' := by
  induction n generalizing m p p' with
  | zero => cases m with
    | zero => exact hG _ _ hr h
    | succ => exact .inl (hG _ _ hr h)
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain h | ⟨i, hi, h⟩ := h
    · exact .inl (hG _ _ hr h)
    · obtain ⟨i', hi', hc⟩ := hs _ _ hr i hi
      exact .inr ⟨i', hi', fun o' => (hc o').elim fun o ho => ih ho (Nat.le_add_left ..) (h o)⟩

theorem Win.mono (hn : n ≤ m) (h : Win G acc next n p) : Win G acc next m p :=
  h.sim (· = ·) (by rintro _ _ rfl; exact id) (by rintro _ _ rfl i hi; exact ⟨i, hi, fun o => ⟨o, rfl⟩⟩) rfl hn

theorem Win.wins (h : Win G acc next n p) : Wins G acc next p := by
  induction n generalizing p with
  | zero => exact .stop h
  | succ n ih => exact h.elim .stop fun ⟨i, hi, h⟩ => .ask i hi fun o => ih (h o)

/-- One cannot win exactly when some set of positions can never be left and contains no goal. -/
theorem not_wins_iff : ¬ Wins G acc next p ↔
    ∃ C : Set P, p ∈ C ∧ ∀ s ∈ C, ¬ G s ∧ ∀ i ∈ acc s, ∃ o, next s i o ∈ C := by
  refine ⟨fun h => ⟨{s | ¬ Wins G acc next s}, h, fun s hs => ⟨fun hG => hs (.stop hG), fun i hi => ?_⟩⟩, ?_⟩
  · by_contra! hn
    exact hs (.ask i hi fun o => not_not.1 (hn o))
  · rintro ⟨C, hp, hC⟩ h
    induction h with
    | stop h => exact (hC _ hp).1 h
    | ask i hi _ ih => exact ((hC _ hp).2 i hi).elim ih

/-- With finitely many outcomes that matter at each choice, a bound can be given in advance. -/
theorem wins_iff_exists_win (h : ∀ p, ∀ i ∈ acc p, ∃ F : Set O, F.Finite ∧ ∀ o ∉ F, G (next p i o)) :
    Wins G acc next p ↔ ∃ n, Win G acc next n p := by
  refine ⟨fun hw => ?_, fun ⟨_, h⟩ => h.wins⟩
  induction hw with
  | stop h => exact ⟨0, h⟩
  | @ask p i hi _ ih =>
    choose N hN using ih
    obtain ⟨F, hF, hFG⟩ := h p i hi
    obtain ⟨M, hM⟩ := (hF.image N).bddAbove
    refine ⟨M + 1, .inr ⟨i, hi, fun o => ?_⟩⟩
    by_cases ho : o ∈ F
    · exact (hN o).mono (hM ⟨o, ho, rfl⟩)
    · exact Win.mono (Nat.zero_le _) (hFG o ho)

/-! ## Undisturbed tests -/

/-- What is still possible after `t i` read `o`. -/
def cell (t : ι → X → O) (Γ : Set X) (i : ι) (o : O) : Set X := {x | x ∈ Γ ∧ t i x = o}

/-- `n` tests from `A` suffice for a common response on `Γ`. -/
abbrev Settled (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) : ℕ → Set X → Prop := Win (Shared R) (fun _ => A) (cell t)

variable {R : X → Y → Prop} {t : ι → X → O} {A B : Set ι} {Γ Δ : Set X}

theorem Settled.mono {Y' : Type*} {R' : X → Y' → Prop} (hR : ∀ S, Shared R S → Shared R' S) (hA : A ⊆ B) (hn : n ≤ m)
    (hΓ : Δ ⊆ Γ) (h : Settled R t A n Γ) : Settled R' t B m Δ :=
  h.sim (fun S T => T ⊆ S) (fun _ _ hT h => (hR _ h).mono hT)
    (fun _ _ hT i hi => ⟨i, hA hi, fun o => ⟨o, fun _ hx => ⟨hT hx.1, hx.2⟩⟩⟩) hΓ hn

theorem Settled.shared_of_agree (h : Settled R t A n Γ) (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty)
    (ha : ∀ i ∈ A, ∀ x ∈ Δ, ∀ y ∈ Δ, t i x = t i y) : Shared R Δ := by
  induction n generalizing Γ with
  | zero => exact Shared.mono h hΔ
  | succ n ih =>
    obtain h | ⟨i, hi, h⟩ := h
    · exact h.mono hΔ
    · obtain ⟨z, hz⟩ := hne
      exact ih (h (t i z)) fun x hx => ⟨hΔ hx, ha i hi x hx z hz⟩

/-- Finitely many tests fail only on a group that they cannot tell apart; all of them, once each, are enough. -/
theorem settled_card_iff [Nonempty Y] {A : Finset ι} (hn : A.card ≤ n) :
    Settled R t A n Γ ↔ ∀ Δ ⊆ Γ, Δ.Nonempty → (∀ i ∈ (A : Set ι), ∀ x ∈ Δ, ∀ y ∈ Δ, t i x = t i y) → Shared R Δ := by
  classical
  refine ⟨fun h Δ hΔ hne ha => h.shared_of_agree hΔ hne ha, fun h => ?_⟩
  refine Settled.mono (fun _ => id) subset_rfl hn subset_rfl ?_
  clear hn
  induction A using Finset.induction_on generalizing Γ with
  | empty =>
    rcases Γ.eq_empty_or_nonempty with rfl | hne
    · exact shared_empty
    · exact h Γ subset_rfl hne (by simp)
  | insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    refine .inr ⟨i, by simp, fun o => Settled.mono (fun _ => id) (by simp) le_rfl subset_rfl
      (ih fun Δ hΔ hne ha => h Δ (fun x hx => (hΔ hx).1) hne ?_)⟩
    intro j hj x hx y hy
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hj) with rfl | hj
    · exact (hΔ hx).2.trans (hΔ hy).2.symm
    · exact ha j (by simpa using hj) x hx y hy

/-! ## A test list that changes with the date -/

/-- `n` rounds, the tests at date `d` being `T d`. -/
abbrev Dated (R : X → Y → Prop) (t : ι → X → O) (n : ℕ) (T : ℕ → Set ι) (Γ : Set X) : Prop :=
  Win (fun s : (ℕ → Set ι) × Set X => Shared R s.2) (fun s => s.1 0) (fun s i o => (fun d => s.1 (d + 1), cell t s.2 i o))
    n (T, Γ)

theorem Dated.wait {T : ℕ → Set ι} (hT : ∀ d, (T d).Nonempty) (w : ℕ) (h : Dated R t n (fun d => T (d + w)) Γ) :
    Dated R t (n + w) T Γ := by
  induction w generalizing T Γ with
  | zero => exact h
  | succ w ih =>
    obtain ⟨i, hi⟩ := hT 0
    refine .inr ⟨i, hi, fun o => ih (T := fun d => T (d + 1)) (fun d => hT _) ?_⟩
    exact Win.sim (fun s s' => s.1 = s'.1 ∧ s'.2 ⊆ s.2) (fun _ _ h hG => hG.mono h.2)
      (fun _ _ h i hi => ⟨i, h.1 ▸ hi, fun o => ⟨o, by rw [h.1], fun _ hx => ⟨h.2 hx.1, hx.2⟩⟩⟩)
      ⟨funext fun d => by congr 1, fun _ hx => hx.1⟩ le_rfl h

theorem Settled.dated {U : Set ι} {T : ℕ → Set ι} {W : ℕ} (hT : ∀ d, (T d).Nonempty)
    (hU : ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w)) (hm : n * (W + 1) ≤ m) (h : Settled R t U n Γ) : Dated R t m T Γ := by
  induction n generalizing T m Γ with
  | zero => exact Win.mono (n := 0) (Nat.zero_le _) h
  | succ n ih =>
    obtain h | ⟨i, hi, h⟩ := h
    · exact Win.mono (n := 0) (Nat.zero_le _) h
    obtain ⟨w, hw, hiw⟩ := hU i hi 0
    rw [Nat.succ_mul] at hm
    refine Win.mono (show m - (w + 1) + 1 + w ≤ m by omega) (Dated.wait hT w (.inr ⟨i, hiw, fun o => ?_⟩))
    exact ih (T := fun d => T (d + 1 + w)) (fun d => hT _)
      (fun i hi d => (hU i hi (d + 1 + w)).imp fun v hv => ⟨hv.1, by convert hv.2 using 2; omega⟩) (by omega) (h o)

end B5
