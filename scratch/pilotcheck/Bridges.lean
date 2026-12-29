import CascadeMemory.Abstraction.Bridges.UnmediatedSteps

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

universe u w
variable {V : Type u} {β : Type w}

theorem claim_c5688 {R : V → V → Prop} {f : V → β} {u v : V} (hne : f u ≠ f v)
    (hconn : ∀ (b : β), ReflTransGen (DelArc (Coarse R f) (f u) (f v)) (f u) b → BlockStrong R f b)
    (htgt : BlockStrong R f (f v)) :
    AdjUnmediated R u v ↔ AdjUnmediated (Coarse R f) (f u) (f v) ∧ UniqueCrossing R f u v :=
  ⟨fun h => ⟨coarse_adjUnmediated_of_adjUnmediated' hne hconn h,
      uniqueCrossing_of_adjUnmediated hne (hconn _ .refl) htgt h⟩,
    fun ⟨h1, h2⟩ => adjUnmediated_of_coarse h1 h2⟩

theorem claim_c7a1f {G : SimpleGraph V} {f : V → β} {u v : V}
    (hadj : (coarseGraph G f).Adj (f u) (f v)) (hb : (coarseGraph G f).IsBridge s(f u, f v))
    (huniq : UniqueCrossing G.Adj f u v) : G.Adj u v ∧ G.IsBridge s(u, v) := by
  obtain ⟨-, x, y, hx, hy, hxy⟩ := hadj
  obtain ⟨rfl, rfl⟩ := huniq x y hxy hx hy
  exact ⟨hxy, isBridge_of_coarse_isBridge hb huniq⟩

theorem claim_ca86c (R : V → V → Prop) (f : V → β) :
    Coarse R f = CoarseO R (fun v b => f v = b) := rfl

def wR3 (a b : Fin 3) : Prop := a = 0 ∧ (b = 1 ∨ b = 2)

def wF3 (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

theorem claim_cf681 : ∃ (R : Fin 3 → Fin 3 → Prop) (f : Fin 3 → Fin 2) (u v : Fin 3),
    f u ≠ f v ∧ (∀ b, ReflTransGen (DelArc (Coarse R f) (f u) (f v)) (f u) b → BlockStrong R f b) ∧
      AdjUnmediated R u v ∧ ¬ UniqueCrossing R f u v := by
  have hf : ∀ p : Fin 3, wF3 p = wF3 0 → p = 0 := by decide
  have hy : ∀ x y : Fin 3, wR3 x y → wF3 y = wF3 1 := by
    rintro x y ⟨-, rfl | rfl⟩ <;> decide
  refine ⟨wR3, wF3, 0, 1, by decide, fun b hb => ?_, ?_, fun h => ?_⟩
  · have hb0 : b = wF3 0 := by
      induction hb with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨⟨-, x, y, -, hy', hxy⟩, hnot⟩ := hstep
        exact absurd ⟨ih, hy'.symm.trans (hy x y hxy)⟩ hnot
    subst hb0
    intro p q hp hq
    obtain rfl := hf p hp
    obtain rfl := hf q hq
    exact .refl
  · rw [adjUnmediated_iff_not_rtg_delArc]
    refine ⟨by decide, ⟨rfl, Or.inl rfl⟩, fun h => ?_⟩
    have key : ∀ x, ReflTransGen (DelArc wR3 0 1) 0 x → x = 0 ∨ x = 2 := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | tail _ hstep _ =>
        obtain ⟨⟨hx0, hc⟩, hnot⟩ := hstep
        rcases hc with rfl | rfl
        · exact absurd ⟨hx0, rfl⟩ hnot
        · exact Or.inr rfl
    rcases key 1 h with h | h <;> exact absurd h (by decide)
  · exact absurd (h 0 2 ⟨rfl, Or.inr rfl⟩ rfl (by decide)).2 (by decide)

def wR4 (a b : Fin 4) : Prop := (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 1)

def wF4 (i : Fin 4) : Fin 3 := if i = 0 then 0 else if i = 1 then 1 else 2

theorem claim_c3ea2 : ∃ (R : Fin 4 → Fin 4 → Prop) (f : Fin 4 → Fin 3) (u v : Fin 4),
    AdjUnmediated R u v ∧ UniqueCrossing R f u v ∧ f u ≠ f v ∧
      ¬ AdjUnmediated (Coarse R f) (f u) (f v) := by
  refine ⟨wR4, wF4, 0, 1, ?_, ?_, by decide, ?_⟩
  · rw [adjUnmediated_iff_not_rtg_delArc]
    refine ⟨by decide, Or.inl ⟨rfl, rfl⟩, fun h => ?_⟩
    have key : ∀ x, ReflTransGen (DelArc wR4 0 1) 0 x → x = 0 ∨ x = 2 := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
        obtain ⟨hR, hnot⟩ := hstep
        rcases ih with rfl | rfl
        · rcases hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h3, -⟩
          · exact absurd ⟨rfl, rfl⟩ hnot
          · exact Or.inr rfl
          · exact absurd h3 (by decide)
        · rcases hR with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h3, -⟩
          · exact absurd h0 (by decide)
          · exact absurd h0 (by decide)
          · exact absurd h3 (by decide)
    rcases key 1 h with h | h <;> exact absurd h (by decide)
  · unfold UniqueCrossing wR4 wF4
    decide
  · rw [adjUnmediated_iff_not_rtg_delArc]
    rintro ⟨-, -, hno⟩
    apply hno
    have e0 : wF4 0 = 0 := by decide
    have e1 : wF4 1 = 1 := by decide
    rw [e0, e1]
    have s1 : DelArc (Coarse wR4 wF4) 0 1 0 2 :=
      ⟨⟨by decide, 0, 2, by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, by decide⟩
    have s2 : DelArc (Coarse wR4 wF4) 0 1 2 1 :=
      ⟨⟨by decide, 3, 1, by decide, by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, by decide⟩
    exact (ReflTransGen.single s1).tail s2

end Cascade.Abstraction.Bridges
