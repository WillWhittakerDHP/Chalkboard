import C3.Main
import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Inquiry.DisturbingTests.HarmlessTests
import CascadeMemory.Inquiry.DisturbingTests.ListReplacement
import CascadeMemory.Settling.Obstructions.Inseparability

/-! # Present declarations re-proved from `C3.play_congr`

Each `new = old` line checks that the statement is the present one, to the letter. -/

set_option autoImplicit false
namespace C3
open Cascade.Inquiry.DisturbingTests AdaptivePlans
open BoundedDisturbance (Tree)
section
variable {X E Y : Type*} (M : Model X E Y)

-- ForkExclusion
theorem run_eq_of_read_final (t : AdaptivePlans.Tree E Y) {x x' : X}
    (h : ∀ p e, M.read e (M.final p x) = M.read e (M.final p x')) : M.run t x = M.run t x' :=
  run_congr (ρ := fun _ x x' => ∀ p e, M.read e (M.final p x) = M.read e (M.final p x'))
    (fun e _ _ _ h => ⟨h [] e, fun p => h (e :: p)⟩) h

-- ListReplacement
theorem run_eq_of_run_preset_eq (t : AdaptivePlans.Tree E Y) {x x' : X}
    (h : ∀ w, M.run (preset w) x = M.run (preset w) x') : M.run t x = M.run t x' :=
  run_congr (ρ := fun _ x x' => ∀ w, M.run (preset w) x = M.run (preset w) x')
    (fun e _ _ _ h => ⟨(List.cons.inj (h [e])).1, fun w => (List.cons.inj (h (e :: w))).2⟩) h
end

-- ExperimentPlans (an old use of a strategy as a source of information about an unchanging subject)
theorem transcript_factors_joint {M E O : Type} (obs : E → M → O) (σ : AdaptivePlans.Tree E O) (m m' : M)
    (h : Cascade.Agreement.view obs m = Cascade.Agreement.view obs m') :
    (Model.mk obs fun _ m => m).run σ m = (Model.mk obs fun _ m => m).run σ m' :=
  run_congr (ρ := fun _ m m' => ∀ e, obs e m = obs e m') (fun e _ _ _ h => ⟨h e, h⟩) (congrFun h)

section
variable {X E Y : Type} {M : Model X E Y}

-- HarmlessTests
theorem run_eq_of_asks_subset (h : ∀ e e' x, M.read e' (M.effect e x) = M.read e' x) {t : AdaptivePlans.Tree E Y}
    {w : List E} {x x' : X} (ht : M.asks t x ⊆ w) (hw : M.run (preset w) x = M.run (preset w) x') :
    M.run t x = M.run t x' :=
  run_congr (ρ := fun t x x' => M.asks t x ⊆ w ∧ ∀ e ∈ w, M.read e x = M.read e x')
    (fun e k x x' ⟨ht, hw⟩ => by
      rw [Model.asks, List.cons_subset] at ht
      exact ⟨hw e ht.1, ht.2, by simpa only [h] using hw⟩) ⟨ht, (Model.run_preset_eq_iff_of_read_effect h).1 hw⟩
end

-- BoundedDisturbance.Tree
theorem run_eq_of_agree {Θ D Ω Ans : Type*} (r : Θ → D → Ω) (T : Tree D Ω Ans) {θ θ' : Θ}
    (h : ∀ d ∈ T.path r θ, r θ' d = r θ d) : T.run r θ' = T.run r θ ∧ T.path r θ' = T.path r θ := by
  obtain ⟨h1, h2, -⟩ := play_congr (M := still fun e x => r x e) (M' := still fun e x => r x e)
    (ρ := fun t x x' => ∀ d ∈ t.path r x, r x' d = r x d)
    (fun e k x x' h => by simp only [Tree.path, List.forall_mem_cons] at h; exact ⟨h.1.symm, h.2⟩) T h
  simp only [← play_still_run, ← play_still_path, h1, h2, and_self]

section
open Cascade.Settling Inquiry.Resolution
variable {X Y ι O : Type}

theorem usesOnly_of_within' {A : Set ι} {σ : Tree ι O Y} {n : ℕ} (h : σ.Within A n) : σ.UsesOnly A :=
  usesOnly_of_within h

-- Settling.Obstructions.Inseparability
theorem warrant_of_settles_inseparable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (σ : Tree ι O Y) (n : ℕ)
    {Γ Δ : Set X} (hw : σ.Within A n) (hs : settles R t σ Γ) (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty)
    (hsep : Inseparable t A Δ) : Δ ∈ mentionSome R :=
  exists_common_of_solves (M := still t) (ρ := fun x x' => ∀ i ∈ A, t i x = t i x') (fun i hi _ _ h => ⟨h i hi, h⟩)
    (usesOnly_of_within hw) ((settles_iff_solves R t σ Γ).1 hs) hΔ (θ₀ := hne.some)
    fun x hx i hi => hsep i hi x hx _ hne.some_mem
end

example : @Model.run_eq_of_read_final = @run_eq_of_read_final := rfl
example : @Model.run_eq_of_run_preset_eq = @run_eq_of_run_preset_eq := rfl
example : @Model.run_eq_of_asks_subset = @run_eq_of_asks_subset := rfl
example : @Tree.run_eq_of_agree = @run_eq_of_agree := rfl
example : @Cascade.Settling.warrant_of_settles_inseparable = @warrant_of_settles_inseparable := rfl
example : @Cascade.Inquiry.DisturbingTests.transcript_factors_joint = @transcript_factors_joint := rfl
end C3
