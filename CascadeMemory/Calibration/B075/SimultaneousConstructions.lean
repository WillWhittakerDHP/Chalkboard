import CascadeMemory.Calibration.B075.VisitedRecordsFromReadings
import CascadeMemory.Organization.Supplier.Modes

/-!
# The same theorem proved twice at the same time

Calibration copy, not corpus material.  On 24 and 25 December 2026 three workers of B075 built organizations for finite
records independently.

* `GluedOrganizations.one_organization_iff` (500 lines) and `VisitedRecords.exists_org_iff` (619 lines) each glue one
  organization per bearer.  The first follows from the second (`one_organization_iff`): their encodings differ, one
  giving a key a proposition to match and the other giving sets of positive and negative keys.
* `RecordsInModes.records_in_modes_iff` (blob `c09c6ee4b7`) and `OrganizationInStates.one_organization_in_states_iff`
  (blob `41ec3798f7`) are one statement, by `rfl`, with two different constructions behind them.
* Both follow from the corpus theorem `Modes.nonempty_fitting_iff`, though that assumes a greatest state and these do
  not: a greatest state is added (`records_iff`).
* So one organization in nested modes adds nothing to the order of states and steps (`organization_adds_nothing`).
-/

set_option autoImplicit false

namespace Calibration.B075.Simultaneous
open Cascade Cascade.Reference Cascade.Organization.Supplier Cascade.Organization.Supplier.Realization
open Cascade.Organization.Supplier.Readings Cascade.Organization.Supplier.Modes

theorem one_organization_iff {T : Type} [Finite T] {K : T → List Key} {p : T → Key → Prop} {s : T → ℕ}
    (hs : Function.Injective s)
    (h : ∀ t, ∃ O : Org, O.wellFormed = true ∧ ∀ k ∈ K t, (O.atoms.holds k (s t) ↔ p t k)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ t, ∀ k ∈ K t, (O.atoms.holds k (s t) ↔ p t k)) ↔
      ¬ ∃ X c t t', (.member X ∈ K t ∧ p t (.member X)) ∧ .inComponent X c ∈ K t' ∧ p t' (.inComponent X c) := by
  have fit (O : Org) (b : ℕ) (t : T) : VisitedRecords.Fits O b {k | k ∈ K t ∧ p t k} {k | k ∈ K t ∧ ¬ p t k} ↔
      ∀ k ∈ K t, (O.atoms.holds k b ↔ p t k) := by
    simp only [VisitedRecords.Fits, Set.mem_ofPred_eq]
    refine ⟨fun h k hk => ⟨fun h' => by_contra fun hn => h.2 k ⟨hk, hn⟩ h', fun hp => h.1 k ⟨hk, hp⟩⟩,
      fun h => ⟨fun k hk => (h k hk.1).2 hk.2, fun k hk h' => hk.2 ((h k hk.1).1 h')⟩⟩
  have := VisitedRecords.exists_org_iff (pos := fun t => {k | k ∈ K t ∧ p t k}) (neg := fun t => {k | k ∈ K t ∧ ¬ p t k})
    hs (fun t => (K t).finite_toSet.subset fun k hk => hk.elim (·.1) (·.1)) N
  simp only [fit] at this
  rw [this, and_iff_right fun t => (h t).imp fun O hO => ⟨hO.1, _, hO.2⟩]
  constructor
  · rintro h ⟨X, c, t, t', h1, h2⟩
    exact h t t' X c h1 h2
  · exact fun h t t' X c h1 h2 => h ⟨X, c, t, t', h1, h2⟩

/-- Copied from `RecordsInModes.lean` (blob `c09c6ee4b7`), where no organization is mentioned. -/
theorem exists_reading_iff {I : Type} [Preorder I] (P Q : List (I × ℕ × ℕ × ℕ)) :
    (∃ r : I → ℕ → ℕ → ℕ → Prop, (∀ i j b X, r i b X 0 → r j b X 0) ∧
        (∀ i j b X ℓ ℓ', i ≤ j → ℓ ≤ ℓ' → r i b X ℓ → r j b X ℓ') ∧
        (∀ x ∈ P, r x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ ∀ x ∈ Q, ¬ r x.1 x.2.1 x.2.2.1 x.2.2.2) ↔
      ¬ ∃ i j b X ℓ ℓ', (i, b, X, ℓ) ∈ P ∧ (j, b, X, ℓ') ∈ Q ∧ (ℓ = 0 ∨ i ≤ j ∧ ℓ ≤ ℓ') := by
  constructor
  · rintro ⟨r, h0, hm, hP, hQ⟩ ⟨i, j, b, X, ℓ, ℓ', h1, h2, h⟩
    refine hQ _ h2 ?_
    rcases h with rfl | ⟨hij, hℓ⟩
    · exact hm j j b X 0 ℓ' le_rfl (Nat.zero_le _) (h0 i j b X (hP _ h1))
    · exact hm i j b X ℓ ℓ' hij hℓ (hP _ h1)
  · intro hno
    refine ⟨fun k b X m => (∃ i, (i, b, X, 0) ∈ P) ∨ ∃ i ℓ, (i, b, X, ℓ) ∈ P ∧ i ≤ k ∧ ℓ ≤ m, ?_, ?_, ?_, ?_⟩
    · rintro i j b X (h | ⟨i', ℓ, h, -, hℓ⟩)
      · exact .inl h
      · obtain rfl : ℓ = 0 := by omega
        exact .inl ⟨i', h⟩
    · rintro i j b X ℓ ℓ' hij hℓ (h | ⟨i', m, h, h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨i', m, h, h1.trans hij, h2.trans hℓ⟩
    · exact fun x hx => .inr ⟨x.1, x.2.2.2, hx, le_rfl, le_rfl⟩
    · rintro x hx (⟨i, h⟩ | ⟨i, ℓ, h, h1, h2⟩)
      · exact hno ⟨i, x.1, _, _, 0, _, h, hx, .inl rfl⟩
      · exact hno ⟨i, x.1, _, _, ℓ, _, h, hx, .inr ⟨h1, h2⟩⟩

/-- In the corpus this statement is an anonymous `example` after `nonempty_fitting_iff`, so nothing can cite it. -/
theorem conflictInModes_reaches_iff {I : Type} [Preorder I] (r : List (I × (Key × ℕ) × Bool))
    (hr : ∀ e ∈ r, ∃ X ℓ, e.2.1.1 = .reaches X ℓ) :
    ConflictInModes r ↔ ∃ i j b X ℓ ℓ', (i, (.reaches X ℓ, b), true) ∈ r ∧ (j, (.reaches X ℓ', b), false) ∈ r ∧
      ℓ ≤ ℓ' ∧ (ℓ = 0 ∨ i ≤ j) := by
  have hr' : ∀ x ∈ (r.map Prod.snd).filter Prod.snd, ∃ X ℓ, x.1.1 = .reaches X ℓ := fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx); exact hr e he
  constructor
  · rintro (⟨⟨i, ⟨k, b⟩, v⟩, he, ⟨j, ⟨k', b'⟩, v'⟩, he', ⟨rfl, rfl⟩, hb, hE, h⟩ | ⟨e, he, e', he', ht, -⟩ |
      ⟨e, he, e', -, -, h⟩ | ⟨e, he, e', -, e'', -, -, -, h⟩)
    · obtain ⟨X, ℓ, rfl⟩ : ∃ X ℓ, k = .reaches X ℓ := hr _ he
      obtain ⟨X', ℓ', rfl⟩ : ∃ X ℓ, k' = .reaches X ℓ := hr _ he'
      obtain rfl : b = b' := hb
      obtain ⟨rfl, hℓ⟩ := hE
      exact ⟨i, j, b, X, ℓ, ℓ', he, he', hℓ, h.imp_left fun h => h.2⟩
    · have := (List.mem_filter.1 he').2
      rw [ht.2] at this; cases this
    · obtain ⟨X, ℓ, hk⟩ := hr' e he
      rw [hk] at h; exact h.elim
    · obtain ⟨X, ℓ, hk⟩ := hr' e he
      rw [hk] at h; exact h.elim
  · rintro ⟨i, j, b, X, ℓ, ℓ', h1, h2, hℓ, h⟩
    exact .inl ⟨_, h1, _, h2, ⟨rfl, rfl⟩, rfl, ⟨rfl, hℓ⟩, h.imp_left fun h => ⟨rfl, h⟩⟩

theorem records_iff {I : Type} [Preorder I] (P Q : List (I × ℕ × ℕ × ℕ)) (N : ℕ) :
    (∃ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧ N ≤ O.n ∧ (∀ i, E i ⊆ O.H.edge) ∧
        (∀ i j, i ≤ j → E i ⊆ E j) ∧
        (∀ x ∈ P, (inMode O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ∧
        ∀ x ∈ Q, ¬ (inMode O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ↔
      ¬ ∃ i j b X ℓ ℓ', (i, b, X, ℓ) ∈ P ∧ (j, b, X, ℓ') ∈ Q ∧ (ℓ = 0 ∨ i ≤ j ∧ ℓ ≤ ℓ') := by
  let f (v : Bool) (x : I × ℕ × ℕ × ℕ) : WithTop I × (Key × ℕ) × Bool := (x.1, (.reaches x.2.2.1 x.2.2.2, x.2.1), v)
  let r := P.map (f true) ++ Q.map (f false)
  have hc : ConflictInModes r ↔ ∃ i j b X ℓ ℓ', (i, b, X, ℓ) ∈ P ∧ (j, b, X, ℓ') ∈ Q ∧ (ℓ = 0 ∨ i ≤ j ∧ ℓ ≤ ℓ') := by
    rw [conflictInModes_reaches_iff r fun e he => by
      rcases List.mem_append.1 he with he | he <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 he <;> exact ⟨_, _, rfl⟩]
    constructor
    · rintro ⟨i, j, b, X, ℓ, ℓ', h1, h2, hℓ, h⟩
      simp only [r, f, List.mem_append, List.mem_map, Prod.mk.injEq, Key.reaches.injEq, Bool.false_eq_true,
        Bool.true_eq_false, and_false, exists_false, or_false, false_or, and_true] at h1 h2
      obtain ⟨⟨i', b, X, ℓ⟩, h1, rfl, ⟨rfl, rfl⟩, rfl⟩ := h1
      obtain ⟨⟨j', b', X', ℓ'⟩, h2, rfl, ⟨rfl, rfl⟩, rfl⟩ := h2
      exact ⟨i', j', _, _, ℓ, ℓ', h1, h2, h.imp_right fun h => ⟨WithTop.coe_le_coe.1 h, hℓ⟩⟩
    · rintro ⟨i, j, b, X, ℓ, ℓ', h1, h2, h⟩
      refine ⟨i, j, b, X, ℓ, ℓ', List.mem_append.2 (.inl (List.mem_map.2 ⟨_, h1, rfl⟩)),
        List.mem_append.2 (.inr (List.mem_map.2 ⟨_, h2, rfl⟩)), ?_, h.imp_right fun h => WithTop.coe_le_coe.2 h.1⟩
      rcases h with rfl | h
      exacts [Nat.zero_le _, h.2]
  rw [← hc, ← nonempty_fitting_iff r N]
  constructor
  · rintro ⟨O, E, w, hN, hE, hm, hP, hQ⟩
    refine ⟨⟨O, fun i => WithTop.recTopCoe O.H.edge E i⟩, w, hN, rfl, ?_, fun e he => ?_⟩
    · intro i j h
      induction j using WithTop.recTopCoe with
      | top =>
        induction i using WithTop.recTopCoe with
        | top => exact fun _ h => h
        | coe i => exact hE i
      | coe j =>
        induction i using WithTop.recTopCoe with
        | top => exact absurd h (WithTop.not_top_le_coe j)
        | coe i => exact hm i j (WithTop.coe_le_coe.1 h)
    · rcases List.mem_append.1 he with he | he <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      · exact iff_of_true (hP x hx) rfl
      · exact iff_of_false (hQ x hx) Bool.false_ne_true
  · rintro ⟨⟨O, E⟩, w, hN, ht, hm, hf⟩
    refine ⟨O, fun i => E i, w, hN, fun i => ht ▸ hm i ⊤ le_top, fun i j h => hm i j (WithTop.coe_le_coe.2 h),
      fun x hx => (hf (f true x) (List.mem_append.2 (.inl (List.mem_map_of_mem hx)))).2 rfl,
      fun x hx h => Bool.false_ne_true ((hf (f false x) (List.mem_append.2 (.inr (List.mem_map_of_mem hx)))).1 h)⟩

/-- A finite record of reach has an organization in nested modes exactly when the order of states and steps allows it. -/
theorem organization_adds_nothing {I : Type} [Preorder I] (P Q : List (I × ℕ × ℕ × ℕ)) (N : ℕ) :
    (∃ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧ N ≤ O.n ∧ (∀ i, E i ⊆ O.H.edge) ∧
        (∀ i j, i ≤ j → E i ⊆ E j) ∧
        (∀ x ∈ P, (inMode O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ∧
        ∀ x ∈ Q, ¬ (inMode O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ↔
      ∃ r : I → ℕ → ℕ → ℕ → Prop, (∀ i j b X, r i b X 0 → r j b X 0) ∧
        (∀ i j b X ℓ ℓ', i ≤ j → ℓ ≤ ℓ' → r i b X ℓ → r j b X ℓ') ∧
        (∀ x ∈ P, r x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ ∀ x ∈ Q, ¬ r x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (records_iff P Q N).trans (exists_reading_iff P Q).symm

#print axioms one_organization_iff
#print axioms records_iff
#print axioms organization_adds_nothing

end Calibration.B075.Simultaneous
