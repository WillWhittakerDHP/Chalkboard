import B2New
set_option autoImplicit false
/-! B2: items 2, 5, 13, 17, 18(d), second trial. -/
namespace V2
open Rival
/-- "Is it so throughout?" as a demand of stage 2: one answer, acceptable where `P` holds. -/
def allOf {S : Type} (P : S → Prop) : Set (Set S) := answers fun x (_ : Unit) => P x
theorem met_allOf {S : Type} {P : S → Prop} {Γ : Set S} : Met (allOf P) Γ ↔ ∀ x ∈ Γ, P x := by
  rw [allOf, met_iff (answers_upper _)]; simp [answers]
/-- 2: four inputs told apart by which such demands are met. -/
theorem four : let no (Γ : Set (Option Bool)) := Met (allOf (· = some false)) Γ; let na (Γ : Set (Option Bool)) := Met (allOf (· = none)) Γ
    (no {some false} ∧ ¬ na {some false}) ∧ (¬ no {none} ∧ na {none}) ∧ (¬ no {some true, some false} ∧ ¬ na {some true, some false}) ∧ (no ∅ ∧ na ∅) := by
  simp [met_allOf]
/-- 5: three situations, two answers, no single-valued question with the same settled states. -/
theorem overlap : let D := answers fun (x : Fin 3) (y : Bool) => x = 1 ∨ (x = 0 ∧ y = false) ∨ (x = 2 ∧ y = true)
    ¬ ∃ (A : Type) (f : Fin 3 → A), ∀ Γ, Met D Γ ↔ Quiet Γ (seen f) := by
  rintro D ⟨A, f, h⟩
  have m (K : Set (Fin 3)) (y : Bool) (k : ∀ x ∈ K, x = 1 ∨ (x = 0 ∧ y = false) ∨ (x = 2 ∧ y = true)) : Met D K :=
    (met_iff (answers_upper _)).2 fun n => n ⟨y, k⟩
  have a := (h _).1 (m {0, 1} false (by rintro _ (rfl | rfl) <;> simp)) 0 (by simp) 1 (by simp)
  have b := (h _).1 (m {1, 2} true (by rintro _ (rfl | rfl) <;> simp)) 1 (by simp) 2 (by simp)
  have e : f 0 = f 2 := (not_not.1 a).trans (not_not.1 b)
  have : Met D {0, 2} := (h _).2 (by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp [seen, e])
  refine this _ le_rfl fun ⟨y, k⟩ => ?_
  have k0 := k 0 (by simp); have k2 := k 2 (by simp)
  cases y <;> simp at k0 k2
/-- 13, 18(d). -/
theorem same_later_iff {S : Type} {D : Set (Set S)} (hD : IsUpperSet D) {Γ Δ : Set S} (hΓ : HasLeast D Γ) (hΔ : HasLeast D Δ) :
    (∀ N, Met D (Γ ∩ N) ↔ Met D (Δ ∩ N)) ↔ ∀ K, Least D K → (K ⊆ Γ ↔ K ⊆ Δ) := by
  constructor
  · have one {Γ Δ : Set S} (h : ∀ N, Met D (Γ ∩ N) ↔ Met D (Δ ∩ N)) (hΔ : HasLeast D Δ) (K) (l : Least D K) (i : K ⊆ Γ) : K ⊆ Δ := by
      have := (not_congr (h K)).1 fun m => m K (Set.subset_inter i le_rfl) l.1
      rw [met_iff hD, not_not] at this
      obtain ⟨L, hL, k⟩ := hΔ _ Set.inter_subset_left this
      by_cases e : L = K
      · exact e ▸ hL.trans Set.inter_subset_left
      · exact (l.2 L (LE.le.ssubset_of_ne (hL.trans Set.inter_subset_right) e) k.1).elim
    exact fun h K l => ⟨one h hΔ K l, one (fun N => (h N).symm) hΓ K l⟩
  · have one {Γ Δ : Set S} (h : ∀ K, Least D K → K ⊆ Δ → K ⊆ Γ) (hΔ : HasLeast D Δ) (N) (m : Met D (Γ ∩ N)) : Met D (Δ ∩ N) := by
      intro K hK d
      obtain ⟨L, hL, l⟩ := hΔ K (hK.trans Set.inter_subset_left) d
      exact m L (Set.subset_inter (h L l ((hL.trans hK).trans Set.inter_subset_left)) ((hL.trans hK).trans Set.inter_subset_right)) l.1
    exact fun h N => ⟨one (fun K l => (h K l).2) hΔ N, one (fun K l => (h K l).1) hΓ N⟩
/-- 17. -/
theorem dated {H : Type} (yes : H → ℕ → Prop) (t : ℕ) {Γ Δ : Set H} (h : Δ ⊆ Γ) (m : Met (allOf (yes · t)) Γ) : Met (allOf (yes · t)) Δ := fun K i => m K (i.trans h)
theorem not_later : Met (allOf fun h : ℕ => 0 < h) {1} ∧ ¬ Met (allOf fun h : ℕ => 1 < h) {1} := by simp [met_allOf]
end V2
#print axioms V2.four
#print axioms V2.overlap
#print axioms V2.same_later_iff
#print axioms V2.not_later
