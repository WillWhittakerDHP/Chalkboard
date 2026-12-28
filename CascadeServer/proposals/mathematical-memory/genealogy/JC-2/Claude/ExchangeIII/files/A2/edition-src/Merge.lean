import MG1
import MG3
/-! Equivalents, checked in both directions. -/
set_option autoImplicit false
namespace Merge
open Cascade.Inquiry.Menus.SufficientPartitions Cascade.Inquiry.Menus.Preservation

section Trivial
variable {G H T Y Mv : Type*} [Group G] [Subsingleton G] [MulAction G H] [MulAction G T] [MulAction G Y]

/-- Without symmetries the new test is the corpus's sufficiency, with a deed for every withdrawal as the move. -/
theorem passes_iff_sufficient {A : H → T → Set Y} {E : Setoid H} :
    G1.Passes G A E ↔ Sufficient (fun φ : T → Y => {h | ∀ t, φ t ∈ A h t}) E := by
  constructor
  · intro p h
    choose φ hφ _ using p h
    exact ⟨φ, fun h' e t => hφ t h' (E.symm e)⟩
  · intro p h t
    obtain ⟨φ, hφ⟩ := p h
    exact ⟨φ t, fun h' e => hφ (E.symm e) t, fun g _ _ => by rw [Subsingleton.elim g 1, one_smul]⟩

/-- Conversely sufficiency is that test with one withdrawal. -/
theorem sufficient_iff_passes [MulAction G Unit] [MulAction G Mv] {K : Mv → Set H} {E : Setoid H} :
    Sufficient K E ↔ G1.Passes G (fun h (_ : Unit) => {m | h ∈ K m}) E := by
  rw [passes_iff_sufficient]
  exact forall_congr' fun h => ⟨fun ⟨m, hm⟩ => ⟨fun _ => m, fun _ e _ => hm e⟩, fun ⟨φ, hφ⟩ => ⟨φ (), fun _ e => hφ e ()⟩⟩

theorem inv_triv (E : Setoid H) : G1.Inv G E := fun g a b e => by
  rwa [Subsingleton.elim g 1, one_smul, one_smul]

/-- What the corpus then adds to `coarsest_iff`: a criterion without the join. -/
theorem coarsest_iff_sharing {A : H → T → Set Y} (ne : ∀ h t, (A h t).Nonempty) :
    (∃ E, IsGreatest {E | G1.Inv G E ∧ G1.Passes G A E} E) ↔
      ∀ h t, ∃ y, ∀ h', (∀ s, (A h s ∩ A h' s).Nonempty) → y ∈ A h' t := by
  simp only [inv_triv, true_and, passes_iff_sufficient]
  refine (exists_coarsest_iff_offers_sharing fun h => ⟨fun t => (ne h t).choose, fun t => (ne h t).choose_spec⟩).trans ?_
  refine forall_congr' fun h => ⟨fun ⟨φ, hφ⟩ t => ⟨φ t, fun h' k => ?_⟩, fun k => ?_⟩
  · choose ψ h1 h2 using k
    exact hφ ⟨ψ, h1, h2⟩ t
  · choose φ hφ using k
    exact ⟨φ, fun h' ⟨ψ, h1, h2⟩ t => hφ t h' fun s => ⟨ψ s, h1 s, h2 s⟩⟩

/-- `single_valued` without symmetries, from the corpus's `isCoarsestSufficient_ker`. -/
theorem single_valued_of_ker (v : H → T → Y) : IsGreatest {E | G1.Inv G E ∧ G1.Passes G (fun h t => {v h t}) E} (Setoid.ker v) := by
  simp only [inv_triv, true_and, passes_iff_sufficient]
  exact isCoarsestSufficient_ker fun h φ => by simp [funext_iff, eq_comm]

/-- `isCoarsestSufficient_ker` from `single_valued`. -/
theorem ker_of_single_valued [MulAction G Unit] [MulAction G Mv] {K : Mv → Set H} {f : H → Mv} (hf : ∀ x m, x ∈ K m ↔ f x = m) :
    IsCoarsestSufficient K (Setoid.ker f) := by
  have h := G1.single_valued (G := G) (v := fun h (_ : Unit) => f h) fun g h t => by simp [Subsingleton.elim g 1]
  have e : G1.verdicts (fun h (_ : Unit) => ({f h} : Set Mv)) = Setoid.ker f := by
    ext a b
    change (fun _ : Unit => ({f a} : Set Mv)) = (fun _ => {f b}) ↔ f a = f b
    simp [funext_iff]
  have k : (fun h (_ : Unit) => {m | h ∈ K m}) = fun h (_ : Unit) => ({f h} : Set Mv) := by
    funext h _; ext m; simp [hf, eq_comm]
  rw [e, ← k] at h
  exact ⟨sufficient_iff_passes.2 h.1.2, fun t ht => h.2 ⟨inv_triv t, sufficient_iff_passes.1 ht⟩⟩
end Trivial

/-- With symmetries it is not: every deed is always right, so the one-block partition is coarsest sufficient, yet no
coarsest supporting record exists. -/
theorem symmetric_differs : (∃ s, IsCoarsestSufficient (fun φ : G1.Out → Bool => {h | ∀ t, φ t ∈ G1.anyName h t}) s) ∧
    ¬ ∃ E, IsGreatest {E | G1.Inv G1.Two E ∧ G1.Passes G1.Two G1.anyName E} E :=
  ⟨⟨⊤, fun _ => ⟨fun _ => true, fun _ _ _ => trivial⟩, fun _ _ => le_top⟩, G1.no_coarsest.2.2.2.2⟩

open Cascade.Support.Conflicts
/-- Every question of standing is one of accusation. -/
theorem stands_iff_verdict {N : Type} {A : Set N} {obj : N → N → Prop} {K : Set N} :
    Stands A obj K ↔ G3.Verdict (G3.Acc (fun i j => obj j i) fun i => {_w : Unit | i ∈ A}) K := by
  rw [G3.acc_verdict]; simp [Stands, Set.Nonempty]

/-- Well-foundedness in the corpus's `existsUnique_stands` is not necessary, so `definite_iff` (over all sayings) says more. -/
theorem stands_unique_not_wf : (∃! K : Set (Fin 3), Stands Set.univ (fun a b => a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) K) ∧
    ¬ WellFounded fun a b : Fin 3 => a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 := by
  refine ⟨⟨{0, 2}, fun e => by fin_cases e <;> simp, fun K h => ?_⟩, fun h => ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp at h0 h1 h2
    ext e; fin_cases e <;> simp <;> tauto
  · obtain ⟨m, hm, k⟩ := h.has_min {1, 2} ⟨1, by simp⟩
    rcases hm with rfl | rfl
    · exact k 2 (by simp) (by simp)
    · exact k 1 (by simp) (by simp)
#print axioms coarsest_iff_sharing
#print axioms ker_of_single_valued
#print axioms stands_unique_not_wf
end Merge
