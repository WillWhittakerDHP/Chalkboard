import C3.Main
import CascadeMemory.Reference.Presentations.OrganizationExperiments
import CascadeMemory.Settling.Remedies.ReportSufficiency
import Cascade.Observation
import Mathlib.Logic.Function.Basic

/-! # Users outside Inquiry, and one definition that Mathlib has -/

set_option autoImplicit false
namespace C3
open Cascade Cascade.Inquiry.DisturbingTests AdaptivePlans
open BoundedDisturbance (Tree)

/-! ### Organizations examined by experiments that change them

`Experiments.not_adaptive_organization` says that no strategy names the organization.  The same argument excludes every
demand under which the two cases have no common acceptable response. -/

section Organization
open Cascade.Reference.Presentations.DependentCarrier Cascade.Reference.Presentations
variable {P : Pres} {E Y A : Type}

theorem experiments_no_common_response (S : Experiments P E Y) {o o' : P.O} (φ : P.Cfg o → P.Cfg o')
    (h : ∀ e, (S o e).map (fun g f => (g f).map id φ) = (S o' e).map fun g f => g (φ f)) {f : P.Cfg o}
    {R : P.Case → A → Prop} {Γ : Set P.Case} (hf : ⟨o, f⟩ ∈ Γ) (hf' : ⟨o', φ f⟩ ∈ Γ)
    (hR : ∀ a, ¬ (R ⟨o, f⟩ a ∧ R ⟨o', φ f⟩ a)) (t : Tree E (Option Y) A) : ¬ Solves S.model R id Γ t := fun hs => by
  have key := (play_eq_of_alike (M := S.model) (M' := S.model) (B := Set.univ)
    (ρ := fun x x' => ∃ f, x = ⟨o, f⟩ ∧ x' = ⟨o', φ f⟩) (fun e _ _ _ ⟨f, h1, h2⟩ => by
      subst h1 h2
      have he := h e
      simp only [Experiments.model]
      cases h1 : S o e <;> cases h2 : S o' e <;> simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at he
      · exact ⟨rfl, f, rfl, rfl⟩
      · have := congrFun he f
        exact ⟨by simp [← this], _, rfl, by simp [← this]; rfl⟩) (usesOnly_univ t) ⟨f, rfl, rfl⟩).2.1
  exact hR _ ⟨hs _ hf, key ▸ hs _ hf'⟩
end Organization

/-! ### Lifting along a map of cases (`Settling.settles_lift_iff`)

Surjectivity is needed in one direction only, and each direction is a line about `Solves`. -/

theorem solves_comap {X E Y A Θ Θ' : Type*} {M : Model X E Y} {R : Θ → A → Prop} {s : Θ → X} {Γ : Set Θ}
    {t : Tree E Y A} (π : Θ' → Θ) (h : Solves M R s Γ t) :
    Solves M (fun θ' => R (π θ')) (s ∘ π) (π ⁻¹' Γ) t := fun _ hθ => h _ hθ

theorem solves_comap_iff {X E Y A Θ Θ' : Type*} {M : Model X E Y} {R : Θ → A → Prop} {s : Θ → X} {Γ : Set Θ}
    {t : Tree E Y A} {π : Θ' → Θ} (hπ : Γ ⊆ Set.range π) :
    Solves M (fun θ' => R (π θ')) (s ∘ π) (π ⁻¹' Γ) t ↔ Solves M R s Γ t :=
  ⟨fun h θ hθ => by obtain ⟨θ', rfl⟩ := hπ hθ; exact h θ' hθ, solves_comap π⟩

/-! ### `Cascade.Observation.Resolves` is `Function.FactorsThrough` on the family -/

theorem resolves_iff_factorsThrough {M O A : Type} {Γ : Set M} {obs : M → O} {q : M → A} :
    Cascade.Observation.Resolves Γ obs q ↔ (Γ.domRestrict q).FactorsThrough (Γ.domRestrict obs) :=
  ⟨fun h a b hab => h a a.2 b b.2 hab, fun h a ha b hb hab => @h ⟨a, ha⟩ ⟨b, hb⟩ hab⟩

theorem resolves_iff_factor {M O A : Type} {Γ : Set M} [Nonempty A] {obs : M → O} {q : M → A} :
    Cascade.Observation.Resolves Γ obs q ↔ ∃ g : O → A, ∀ m ∈ Γ, q m = g (obs m) := by
  rw [resolves_iff_factorsThrough, Function.factorsThrough_iff]
  exact exists_congr fun g => ⟨fun h m hm => congrFun h ⟨m, hm⟩, fun h => funext fun m => h m m.2⟩
example : @Cascade.Observation.resolves_iff_factor = @resolves_iff_factor := rfl

#print axioms experiments_no_common_response
#print axioms solves_comap_iff
#print axioms resolves_iff_factor
end C3
