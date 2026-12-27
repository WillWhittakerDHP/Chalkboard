import Mathlib
/-! Codex's promise results (Reciprocal, section V), rebuilt. A clear is legal only when every item in its mask is present. -/
set_option autoImplicit false
open Finset
namespace Guard
open Classical
variable {M T W : Type}

/-- `(t, true)` fills the mask `t`, `(t, false)` clears it. -/
noncomputable def act (A : T → M → Prop) (X : M → Bool) (c : T × Bool) : M → Bool := fun m => if A c.1 m then c.2 else X m
noncomputable def run (A : T → M → Prop) (X : M → Bool) (w : List (T × Bool)) : M → Bool := w.foldl (act A) X
def Legal (A : T → M → Prop) : (M → Bool) → List (T × Bool) → Prop
  | _, [] => True
  | X, c :: w => (c.2 = false → ∀ m, A c.1 m → X m = true) ∧ Legal A (act A X c) w
noncomputable def total [Fintype M] [AddCommMonoid W] (lab : M → W) (X : M → Bool) : W := ∑ m, if X m then lab m else 0

def compile (w : List (T × Bool)) : List (T × Bool) := w.flatMap fun c => if c.2 then [c] else [(c.1, true), c]

/-- **The compiler**: a word at most twice as long, legal from every stock, with the same final stock. -/
theorem compile_spec (A : T → M → Prop) (w : List (T × Bool)) :
    (compile w).length ≤ 2 * w.length ∧ ∀ X, Legal A X (compile w) ∧ run A X (compile w) = run A X w := by
  induction w with
  | nil => exact ⟨by simp [compile], fun X => ⟨trivial, rfl⟩⟩
  | cons c w ih =>
    obtain ⟨t, b⟩ := c
    cases b
    · have e : compile ((t, false) :: w) = (t, true) :: (t, false) :: compile w := by simp [compile]
      have a : ∀ X, act A (act A X (t, true)) (t, false) = act A X (t, false) := fun X => by
        funext m; by_cases h : A t m <;> simp [act, h]
      refine ⟨by rw [e]; simp only [List.length_cons]; omega, fun X => ?_⟩
      rw [e]
      refine ⟨⟨by simp, fun _ m hm => by simp [act, hm], (ih.2 _).1⟩, ?_⟩
      show run A (act A (act A X (t, true)) (t, false)) (compile w) = run A (act A X (t, false)) w
      rw [a]; exact (ih.2 _).2
    · have e : compile ((t, true) :: w) = (t, true) :: compile w := by simp [compile]
      refine ⟨by rw [e]; simp only [List.length_cons]; omega, fun X => ?_⟩
      rw [e]
      exact ⟨⟨by simp, (ih.2 _).1⟩, (ih.2 _).2⟩

/-- Promises change no stock equivalence: legal words on both stocks separate them iff some word does, for every observer. -/
theorem same_futures {V : Type} (A : T → M → Prop) (o : (M → Bool) → V) (X Y : M → Bool) :
    (∀ w, Legal A X w → Legal A Y w → o (run A X w) = o (run A Y w)) ↔ ∀ w, o (run A X w) = o (run A Y w) :=
  ⟨fun h w => by
    have := (compile_spec A w).2
    rw [← (this X).2, ← (this Y).2]; exact h _ (this X).1 (this Y).1, fun h w _ _ => h w⟩

section Sharp
variable (k : ℕ)
abbrev It := (Fin k × Bool) ⊕ Bool
def mask : Fin k → It k → Prop := fun t m => ∃ b, m = .inl (t, b)
def st (x : Bool) : It k → Bool := fun m => m.elim (fun p => p.2) (fun y => y == x)

theorem run_out (X : It k → Bool) (w : List (Fin k × Bool)) (y : Bool) : run (mask k) X w (.inr y) = X (.inr y) := by
  induction w generalizing X with
  | nil => rfl
  | cons c w ih => exact (ih _).trans (by simp [act, mask])

/-- Without a clear at `t`, the present item stays. -/
theorem stays (t : Fin k) (w : List (Fin k × Bool)) (h : (t, false) ∉ w) (X : It k → Bool) (hX : X (.inl (t, true)) = true) :
    run (mask k) X w (.inl (t, true)) = true := by
  induction w generalizing X with
  | nil => exact hX
  | cons c w ih =>
    refine ih (fun e => h (List.mem_cons_of_mem _ e)) _ ?_
    by_cases e : c.1 = t
    · have : c.2 = true := by
        by_contra hc
        exact h (List.mem_cons.2 (.inl (Prod.ext e.symm (by simpa using hc : c.2 = false).symm)))
      simp [act, mask, e, this]
    · simp [act, mask, Ne.symm e, hX]

/-- A legal clear at `t` needs a fill at `t` first while the absent item is absent. -/
theorem fills (t : Fin k) (w : List (Fin k × Bool)) (X : It k → Bool) (hX : X (.inl (t, false)) = false)
    (hl : Legal (mask k) X w) (h : (t, false) ∈ w) : (t, true) ∈ w := by
  induction w generalizing X with
  | nil => simp at h
  | cons c w ih =>
    by_cases e : c.1 = t
    · rcases hc : c.2 with _ | _
      · have := hl.1 hc (.inl (t, false)) ⟨false, by rw [e]⟩
        rw [hX] at this; simp at this
      · exact List.mem_cons.2 (.inl (Prod.ext e.symm hc.symm))
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd rfl e
      · exact List.mem_cons_of_mem _ (ih _ (by simp [act, mask, Ne.symm e, hX]) hl.2 h)

/-- **Sharp**: when addition does not cancel, `k` clears separate the stocks, but every legal separating word has length
at least `2 * k`. -/
theorem double [AddCommMonoid W] (a b c : W) (e : a + b = a + c) (hbc : b ≠ c) :
    ∃ lab : It k → W,
      total lab (run (mask k) (st k true) (univ.toList.map fun t => (t, false))) ≠
        total lab (run (mask k) (st k false) (univ.toList.map fun t => (t, false))) ∧
      ∀ w, Legal (mask k) (st k true) w →
        total lab (run (mask k) (st k true) w) ≠ total lab (run (mask k) (st k false) w) → 2 * k ≤ w.length := by
  refine ⟨fun m => m.elim (fun p => if p.2 then a else 0) fun y => if y then b else c, ?_, ?_⟩
  · have hz : ∀ (l : List (Fin k)) (X : It k → Bool) (t : Fin k) (y : Bool), t ∈ l →
        run (mask k) X (l.map fun t => (t, false)) (.inl (t, y)) = false := by
      intro l
      have keep : ∀ (l : List (Fin k)) (X : It k → Bool) (t : Fin k) (y : Bool), X (.inl (t, y)) = false →
          run (mask k) X (l.map fun t => (t, false)) (.inl (t, y)) = false := by
        intro l
        induction l with
        | nil => exact fun X t y h => h
        | cons u l ih => exact fun X t y h => ih _ t y (by by_cases q : u = t <;> simp [act, mask, h])
      induction l with
      | nil => simp
      | cons u l ih =>
        intro X t y ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact keep l _ t y (by simp [act, mask])
        · exact ih _ t y ht
    simp only [total, Fintype.sum_sum_type, run_out]
    have z : ∀ x (p : Fin k × Bool), run (mask k) (st k x) (univ.toList.map fun t => (t, false)) (.inl p) = false :=
      fun x p => hz _ _ p.1 p.2 (by simp)
    simp only [z]
    simpa [st] using hbc
  · intro w hl hne
    have clr : ∀ t, (t, false) ∈ w := by
      intro t
      by_contra ht
      refine hne ?_
      simp only [total, Fintype.sum_sum_type, run_out]
      have same : ∀ p : Fin k × Bool, run (mask k) (st k true) w (.inl p) = run (mask k) (st k false) w (.inl p) := by
        have : ∀ (w : List (Fin k × Bool)) (X Y : It k → Bool), (∀ p, X (.inl p) = Y (.inl p)) →
            ∀ p, run (mask k) X w (.inl p) = run (mask k) Y w (.inl p) := by
          intro w
          induction w with
          | nil => exact fun X Y h => h
          | cons c w ih => exact fun X Y h => ih _ _ fun p => by simp only [act]; split_ifs <;> simp [h]
        exact this w _ _ fun p => rfl
      simp only [same]
      rw [← add_sum_erase univ _ (mem_univ ((t, true) : Fin k × Bool)),
        ← same, stays k t w ht _ rfl]
      simp only [Sum.elim_inl, ite_true]
      have q : a + ∑ y : Bool, (if st k true (.inr y) then (if y then b else c) else 0) =
          a + ∑ y : Bool, (if st k false (.inr y) then (if y then b else c) else 0) := by
        have e1 : (∑ y : Bool, (if st k true (.inr y) then (if y then b else c) else 0)) = b := by simp [st]
        have e2 : (∑ y : Bool, (if st k false (.inr y) then (if y then b else c) else 0)) = c := by simp [st]
        rw [e1, e2, e]
      rw [add_right_comm]
      refine (congrArg (· + _) q).trans ?_
      rw [add_right_comm]
      rfl
    have sub : (univ : Finset (Fin k × Bool)) ⊆ w.toFinset := by
      rintro ⟨t, y⟩ _
      cases y
      · simpa using clr t
      · simpa using fills k t w _ rfl hl (clr t)
    have := (card_le_card sub).trans (List.toFinset_card_le w)
    simp at this; omega
end Sharp
#print axioms compile_spec
#print axioms same_futures
#print axioms double
end Guard
