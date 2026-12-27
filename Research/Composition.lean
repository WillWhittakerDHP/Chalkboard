import CascadeMemory.Inquiry.WarrantedDates.Warranted

/-! Disposable trial for CE-41: which consumers can be built from components' answers alone. -/

namespace Research.Composition
open Cascade.Inquiry.WarrantedDates

variable {Η T : Type*}

theorem both (H : Set Η) (C D : Η → T → Prop) :
    warranted H (fun h t => C h t ∧ D h t) = warranted H C ∩ warranted H D := by
  ext t
  simp only [warranted, Set.mem_setOf_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem either_sound (H : Set Η) (C D : Η → T → Prop) :
    warranted H C ∪ warranted H D ⊆ warranted H (fun h t => C h t ∨ D h t) := by
  rintro t (h | h) x hx
  · exact Or.inl (h x hx)
  · exact Or.inr (h x hx)

/-- No function of the two components' answers gives the answer to `or`. -/
theorem either_not_from_parts :
    ¬ ∃ f : Set Unit → Set Unit → Set Unit, ∀ (H : Set Bool) (C D : Bool → Unit → Prop),
      warranted H (fun h t => C h t ∨ D h t) = f (warranted H C) (warranted H D) := by
  rintro ⟨f, hf⟩
  have h1 := hf Set.univ (fun h _ => h = true) (fun h _ => h = false)
  have h2 := hf Set.univ (fun h _ => h = true) (fun h _ => h = true)
  have e : warranted (Set.univ : Set Bool) (fun h (_ : Unit) => h = false)
      = warranted (Set.univ : Set Bool) (fun h (_ : Unit) => h = true) := by
    ext t; simp [warranted]
  rw [e, ← h2] at h1
  have : () ∈ warranted (Set.univ : Set Bool) (fun h (_ : Unit) => h = true ∨ h = false) := by
    intro h _; cases h <;> simp
  rw [h1] at this
  simpa using this false trivial

/-- "Not warranted" is not "warranted not". -/
theorem not_warranted_not :
    () ∉ warranted (Set.univ : Set Bool) (fun h (_ : Unit) => h = true) ∧
    () ∉ warranted (Set.univ : Set Bool) (fun h (_ : Unit) => ¬ h = true) :=
  ⟨fun h => by simpa using h false trivial, fun h => h true trivial rfl⟩

/-- Two families with the same possible values at each of two dates, and different answers to a question about both. -/
theorem ranges_forget_what_is_shared :
    ∃ H H' : Set (Bool × Bool), Prod.fst '' H = Prod.fst '' H' ∧ Prod.snd '' H = Prod.snd '' H' ∧
      () ∈ warranted H (fun h (_ : Unit) => h.1 = h.2) ∧ () ∉ warranted H' (fun h (_ : Unit) => h.1 = h.2) := by
  refine ⟨{h | h.1 = h.2}, Set.univ, ?_, ?_, fun h hh => hh, fun h => by simpa using h (true, false) trivial⟩
  · ext b; simp
  · ext b; simp

/-- An implementation that is itself the mathematics: every reading off by at most `e`, in whole units. -/
def check (base house outer e at_ : ℤ) : Bool := decide (at_ ≤ base + house - outer - 3 * e)

theorem check_iff (base house outer e at_ : ℤ) (he : 0 ≤ e) :
    check base house outer e at_ = true ↔
      () ∈ warranted {h : ℤ × ℤ × ℤ | |h.1 - base| ≤ e ∧ |h.2.1 - house| ≤ e ∧ |h.2.2 - outer| ≤ e}
        (fun h (_ : Unit) => at_ ≤ h.1 + h.2.1 - h.2.2) := by
  simp only [check, decide_eq_true_eq, warranted, Set.mem_setOf_eq, abs_le]
  constructor
  · rintro h ⟨a, b, c⟩ hh
    dsimp only at hh ⊢
    omega
  · intro h
    have := h (base - e, house - e, outer + e) (by dsimp only; omega)
    dsimp only at this
    omega

#eval (check 32 12 20 1 1, check 32 0 0 1 32)

end Research.Composition
