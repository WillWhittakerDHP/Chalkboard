import Mathlib
/-! A procedure with a search bound, shared by both trials: always split by the first test that separates. -/
set_option autoImplicit false
namespace V
inductive Ver | yes | no | gaveUp deriving DecidableEq, Repr
section
variable {X E O Y : Type} [DecidableEq O]
def sep (t : E → X → O) (Γ : List X) (e : E) : Bool := Γ.any fun x => Γ.any fun y => decide (t e x ≠ t e y)
def ok (R : X → Y → Bool) (Ys : List Y) (Γ : List X) : Bool := Ys.any fun y => Γ.all fun x => R x y
def join (l : List Ver) : Ver := if .no ∈ l then .no else if .gaveUp ∈ l then .gaveUp else .yes
def solve (R : X → Y → Bool) (Ys : List Y) (t : E → X → O) (A : List E) : ℕ → List X → Ver
  | 0, Γ => if ok R Ys Γ then .yes else match A.find? (sep t Γ) with
    | none => .no
    | some _ => .gaveUp
  | n + 1, Γ => if ok R Ys Γ then .yes else match A.find? (sep t Γ) with
    | none => .no
    | some e => join ((Γ.map (t e)).map fun o => solve R Ys t A n (Γ.filter fun x => t e x = o))
variable {R : X → Y → Bool} {Ys : List Y} {t : E → X → O} {A : List E}
theorem ok_iff (h : ∀ y, y ∈ Ys) {Γ : List X} : ok R Ys Γ = true ↔ ∃ y, ∀ x ∈ Γ, R x y = true := by simp [ok, h]
theorem sep_iff {Γ : List X} {e : E} : sep t Γ e = true ↔ ∃ x ∈ Γ, ∃ y ∈ Γ, t e x ≠ t e y := by simp [sep]
theorem solve_eq (n : ℕ) (Γ : List X) : solve R Ys t A n Γ = if ok R Ys Γ then .yes else match A.find? (sep t Γ), n with
    | none, _ => .no
    | some _, 0 => .gaveUp
    | some e, n + 1 => join ((Γ.map (t e)).map fun o => solve R Ys t A n (Γ.filter fun x => t e x = o)) := by
  cases n <;> rw [solve] <;> split_ifs <;> cases A.find? (sep t Γ) <;> rfl
/-- It answers whenever the bound is at least the number of cases. -/
theorem solve_ends : ∀ (n : ℕ) (Γ : List X), Γ.length ≤ n → solve R Ys t A n Γ ≠ .gaveUp := by
  intro n
  induction n with
  | zero =>
    intro Γ h
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    rw [solve_eq]; split_ifs
    · simp
    · have : A.find? (sep t ([] : List X)) = none := List.find?_eq_none.2 fun e _ => by simp [sep]
      simp [this]
  | succ n ih =>
    intro Γ h
    rw [solve_eq]; split_ifs
    · simp
    · cases hf : A.find? (sep t Γ) with
      | none => simp
      | some e =>
        obtain ⟨x, hx, y, hy, hne⟩ := sep_iff.1 (List.find?_some hf)
        have : Ver.gaveUp ∉ (Γ.map (t e)).map fun o => solve R Ys t A n (Γ.filter fun x => t e x = o) := by
          intro hm
          obtain ⟨o, -, ho⟩ := List.mem_map.1 hm
          refine ih _ ?_ ho
          have : (Γ.filter fun x => t e x = o).length < Γ.length := by
            rw [List.length_filter_lt_length_iff_exists]
            by_cases c : t e x = o
            · exact ⟨y, hy, by simpa using fun k => hne (c.trans k.symm)⟩
            · exact ⟨x, hx, by simpa using c⟩
          omega
        simp only [join]; split_ifs <;> simp
theorem join_yes {l : List Ver} (h : join l = .yes) : ∀ v ∈ l, v = .yes := by
  unfold join at h; split_ifs at h with a b
  intro v hv; cases v
  exacts [rfl, (a hv).elim, (b hv).elim]
theorem join_no {l : List Ver} (h : join l = .no) : Ver.no ∈ l := by
  unfold join at h; split_ifs at h with a; exact a
end
end V
