import Mathlib
/-! Codex's certificate for one given pair of goals (JC-2, comment 8130905163), checked from the raw definitions. -/
set_option autoImplicit false
namespace Traps
variable {S : Type*} (R : S → Set S → Prop)
/-- finitely deep use of the reductions `R` brings `s` into `G` -/
inductive Cov (G : Set S) : S → Prop
  | goal {s} : s ∈ G → Cov G s
  | step {s U} : R s U → (∀ u ∈ U, Cov G u) → Cov G s
def Trap (T : Set S) : Prop := ∀ s ∈ T, ∀ U, R s U → ∃ u ∈ U, u ∈ T
/-- the union of all traps avoiding `K` -/
def B (K : Set S) : Set S := ⋃₀ {T | Trap R T ∧ Disjoint T K}
variable {R}
theorem Trap.not_cov {T K : Set S} (h : Trap R T) (hd : Disjoint T K) {s : S} (hs : s ∈ T) : ¬ Cov R K s := by
  intro hc
  induction hc with
  | goal hk => exact Set.disjoint_left.1 hd hs hk
  | step hr _ ih => obtain ⟨u, hu, ht⟩ := h _ hs _ hr; exact ih u hu ht
theorem trap_fail (K : Set S) : Trap R {s | ¬ Cov R K s} := fun s hs U hr => by
  by_contra h; push Not at h
  exact hs (.step hr fun u hu => not_not.1 fun hn => h u hu hn)
theorem mem_B {K : Set S} {s : S} : s ∈ B R K ↔ ¬ Cov R K s :=
  ⟨fun ⟨_, ⟨ht, hd⟩, hs⟩ => ht.not_cov hd hs, fun h => ⟨_, ⟨trap_fail K, Set.disjoint_left.2 fun _ hs hk => hs (.goal hk)⟩, h⟩⟩
/-- Codex's claim: correct, with no hypothesis on the goals or the reductions. -/
theorem pair_iff_two_traps (G H : Set S) : (∀ s, Cov R G s → Cov R H s → Cov R (G ∩ H) s) ↔
    ∃ T₁ T₂, Trap R T₁ ∧ Trap R T₂ ∧ Disjoint T₁ G ∧ Disjoint T₂ H ∧ B R (G ∩ H) = T₁ ∪ T₂ := by
  constructor
  · intro h
    refine ⟨{s | ¬ Cov R G s}, {s | ¬ Cov R H s}, trap_fail G, trap_fail H, Set.disjoint_left.2 fun _ a b => a (.goal b),
      Set.disjoint_left.2 fun _ a b => a (.goal b), Set.ext fun s => ?_⟩
    rw [mem_B]
    refine ⟨fun hn => ?_, ?_⟩
    · by_contra hc; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc; exact hn (h s hc.1 hc.2)
    · have mono {K L : Set S} (hKL : K ⊆ L) {s} (hc : Cov R K s) : Cov R L s := by
        induction hc with
        | goal hk => exact .goal (hKL hk)
        | step hr _ ih => exact .step hr ih
      rintro (hg | hh) hc
      exacts [hg (mono Set.inter_subset_left hc), hh (mono Set.inter_subset_right hc)]
  · rintro ⟨T₁, T₂, h1, h2, d1, d2, he⟩ s hg hh
    by_contra hn
    have : s ∈ T₁ ∪ T₂ := he ▸ mem_B.2 hn
    exact this.elim (fun h => h1.not_cov d1 h hg) (fun h => h2.not_cov d2 h hh)

/-- Codex's separation from a condition on all pairs: one step to `a` or to `b`. The pair `{a}`, `{b}` fails at `s`; `{a,s}`, `{b,s}` never does. -/
inductive Ex | s | a | b
def step : Ex → Set Ex → Prop := fun x U => x = .s ∧ (U = {.a} ∨ U = {.b})
theorem ex_fails : ¬ ∀ x, Cov step {Ex.a} x → Cov step {Ex.b} x → Cov step ({Ex.a} ∩ {Ex.b}) x := by
  intro h
  have hs := h .s (.step ⟨rfl, .inl rfl⟩ fun u hu => .goal hu) (.step ⟨rfl, .inr rfl⟩ fun u hu => .goal hu)
  have tr : Trap step (Set.univ : Set Ex) := by
    rintro x - U ⟨_, rfl | rfl⟩ <;> exact ⟨_, rfl, trivial⟩
  exact tr.not_cov (by rw [Set.disjoint_left]; rintro (_|_|_) - ⟨h1, h2⟩ <;> cases h1 <;> cases h2) (Set.mem_univ _) hs
theorem ex_holds : ∀ x, Cov step {Ex.a, .s} x → Cov step {Ex.b, .s} x → Cov step ({Ex.a, .s} ∩ {Ex.b, .s}) x := by
  have t (y : Ex) (hy : y ≠ .s) : Trap step {y} := by rintro _ rfl U ⟨h, _⟩; exact (hy h).elim
  rintro (_|_|_) hg hh
  · exact .goal ⟨by simp, by simp⟩
  · exact ((t .a (by simp)).not_cov (by simp) rfl hh).elim
  · exact ((t .b (by simp)).not_cov (by simp) rfl hg).elim
end Traps
#print axioms Traps.pair_iff_two_traps
#print axioms Traps.ex_fails
#print axioms Traps.ex_holds
