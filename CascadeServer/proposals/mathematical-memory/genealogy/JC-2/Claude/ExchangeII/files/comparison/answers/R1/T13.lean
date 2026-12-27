import Mathlib
import Form.Identity
import Form.LeafClaimWitness

set_option autoImplicit false

namespace Task

open _root_.Form _root_.Form.LeafClaim

def Sided (m : ℕ) : Bool → Claim → Prop
  | _, .tt | _, .ff | _, .within _ _ | _, .same _ _ => True
  | b, .reach (.var _) (.var _) ℓ => b = true ∨ ℓ ≤ m
  | b, .reach _ _ _ => b = true
  | b, .ex _ _ φ => b = true ∧ Sided m b φ
  | b, .all _ _ φ => b = false ∧ Sided m b φ
  | b, .not φ => Sided m (!b) φ
  | b, .and φ ψ | b, .or φ ψ => Sided m b φ ∧ Sided m b ψ

def Mixed (m : ℕ) : Claim → Prop
  | .tt | .ff | .within _ _ | .same _ _ | .reach _ _ _ => True
  | .ex _ _ φ => Sided m true φ
  | .all _ _ φ => Sided m false φ
  | .not φ => Mixed m φ
  | .and φ ψ | .or φ ψ => Mixed m φ ∧ Mixed m ψ

def weight : Claim → ℕ
  | .tt | .ff | .within _ _ | .same _ _ => 1
  | .reach _ _ ℓ => ℓ + 1
  | .ex _ _ φ | .all _ _ φ | .not φ => weight φ + 1
  | .and φ ψ | .or φ ψ => weight φ + weight ψ + 1

theorem walk_support {E : List Edge} {L : List ℕ} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) {k a b : ℕ}
    (w : Walk E k a b) (ha : a ∈ L) : ∃ S ⊆ L, S.length ≤ k + 1 ∧ a ∈ S ∧
      ∀ E' : List Edge, (∀ e ∈ E, e.1 ∈ S → e.2 ∈ S → e ∈ E') → Walk E' k a b := by
  induction w with
  | nil a => exact ⟨[a], by simpa using ha, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b h w ih =>
    obtain ⟨S, hS, hl, hm, hw⟩ := ih (hE _ h).2
    refine ⟨a :: S, List.cons_subset.2 ⟨ha, hS⟩, by simpa using hl, by simp, fun E' hE' => ?_⟩
    exact .cons (hE' _ h (by simp) (by simp [hm])) (hw E' fun e he h1 h2 => hE' e he (by simp [h1]) (by simp [h2]))

/-- The induced part of `G` on the leaves `S`. -/
def sub (G : Comp) (S : List ℕ) : Comp :=
  ⟨S, G.owner, G.E.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)⟩

theorem mem_subE {G : Comp} {S : List ℕ} {e : Edge} : e ∈ (sub G S).E ↔ e ∈ G.E ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [sub, List.mem_filter]

theorem sub_end {P : Pres} {G : Comp} {S : List ℕ} {ρ : Env} (e : End) :
    End.mem P (sub G S) some ρ e = End.mem P G some ρ e := by cases e <;> rfl

theorem sub_leafOf {P : Pres} {G : Comp} {S : List ℕ} {x a : ℕ} (hS : S ⊆ G.leaves) :
    leafOf P (sub G S) some x a ↔ a ∈ S ∧ leafOf P G some x a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, hS h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

theorem env_update {ρ : Env} {S : List ℕ} (h : ∀ i a, ρ i = some a → a ∈ S) {i a : ℕ} (ha : a ∈ S) :
    ∀ j c, Function.update ρ i (some a) j = some c → c ∈ S := by
  intro j c hc
  by_cases hj : j = i
  · subst hj; simp at hc; exact hc ▸ ha
  · rw [Function.update_of_ne hj] at hc; exact h j c hc

theorem route_mono {P : Pres} {G : Comp} {S : List ℕ} {ρ : Env} {s t : End} {ℓ : ℕ}
    (h : PF.holds P (sub G S) some noBase ρ (.reach s t ℓ)) : PF.holds P G some noBase ρ (.reach s t ℓ) := by
  simp only [PF.holds, sub_end] at h ⊢
  obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
  exact ⟨a, c, k, ha, hc, h1, h2, w.mono fun e he => (mem_subE.1 he).1⟩

theorem sided_false_reach {s t : End} {ℓ : ℕ} (h : Sided 1 false (.reach s t ℓ)) :
    ∃ i j, s = .var i ∧ t = .var j ∧ ℓ ≤ 1 := by
  cases s <;> cases t <;> simp [Sided] at h
  exact ⟨_, _, rfl, rfl, h⟩

theorem reflect {P : Pres} {G : Comp} {S : List ℕ} (hS : S ⊆ G.leaves) (φ : Claim) : ∀ (b : Bool) (ρ : Env),
    Sided 1 b φ → (∀ i a, ρ i = some a → a ∈ S) →
    (PF.holds P (sub G S) some noBase ρ φ ↔ b = true) → (PF.holds P G some noBase ρ φ ↔ b = true) := by
  induction φ with
  | tt => exact fun _ _ _ _ h => h
  | ff => exact fun _ _ _ _ h => h
  | base e => exact e.elim
  | reach s t ℓ =>
    intro b ρ hs hρ h
    cases b with
    | true => exact iff_of_true (route_mono (h.2 rfl)) rfl
    | false =>
      obtain ⟨i, j, rfl, rfl, hl⟩ := sided_false_reach hs
      refine iff_of_false (fun hG => ?_) (by simp)
      refine absurd (h.1 ?_) (by simp)
      simp only [PF.holds, sub_end] at hG ⊢
      obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := hG
      obtain rfl : k = 1 := by omega
      refine ⟨a, c, 1, ha, hc, h1, h2, ?_⟩
      cases w with
      | cons he w =>
        cases w with
        | nil => exact .cons (mem_subE.2 ⟨he, hρ i _ ha, hρ j _ hc⟩) (.nil _)
  | within i x =>
    intro b ρ _ hρ h
    rw [← h]
    simp only [PF.holds, sub_leafOf hS]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, hρ i a h1, h2⟩, fun ⟨a, h1, _, h2⟩ => ⟨a, h1, h2⟩⟩
  | same i j => exact fun _ _ _ _ h => h
  | ex i x φ ih =>
    intro b ρ hs hρ h
    obtain ⟨rfl, hs⟩ := hs
    obtain ⟨a, ha, h⟩ := h.2 rfl
    obtain ⟨ha, hl⟩ := (sub_leafOf hS).1 ha
    exact iff_of_true ⟨a, hl, (ih true _ hs (env_update hρ ha) (iff_of_true h rfl)).2 rfl⟩ rfl
  | all i x φ ih =>
    intro b ρ hs hρ h
    obtain ⟨rfl, hs⟩ := hs
    refine iff_of_false (fun hG => absurd (h.1 fun a ha => ?_) (by simp)) (by simp)
    obtain ⟨ha, hl⟩ := (sub_leafOf hS).1 ha
    by_contra hn
    exact absurd ((ih false _ hs (env_update hρ ha) (iff_of_false hn (by simp))).1 (hG a hl)) (by simp)
  | not φ ih =>
    intro b ρ hs hρ h
    have := ih (!b) ρ hs hρ
    simp only [PF.holds] at h ⊢
    cases b <;> simp_all
  | and φ ψ ih1 ih2 =>
    intro b ρ hs hρ h
    have h1 := ih1 b ρ hs.1 hρ
    have h2 := ih2 b ρ hs.2 hρ
    simp only [PF.holds] at h ⊢
    cases b <;> simp_all <;> tauto
  | or φ ψ ih1 ih2 =>
    intro b ρ hs hρ h
    have h1 := ih1 b ρ hs.1 hρ
    have h2 := ih2 b ρ hs.2 hρ
    simp only [PF.holds] at h ⊢
    cases b <;> simp_all <;> tauto

theorem persist {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) :
    ∀ (b : Bool) (ρ : Env), Sided 1 b φ → (∀ i a, ρ i = some a → a ∈ G.leaves) →
    (PF.holds P G some noBase ρ φ ↔ b = true) →
    ∃ W : List ℕ, W ⊆ G.leaves ∧ W.length ≤ weight φ ∧ ∀ S, W ⊆ S → S ⊆ G.leaves →
      (∀ i a, ρ i = some a → a ∈ S) → (PF.holds P (sub G S) some noBase ρ φ ↔ b = true) := by
  induction φ with
  | tt => exact fun _ _ _ _ h => ⟨[], by simp, by simp, fun _ _ _ _ => h⟩
  | ff => exact fun _ _ _ _ h => ⟨[], by simp, by simp, fun _ _ _ _ => h⟩
  | base e => exact e.elim
  | reach s t ℓ =>
    intro b ρ hs hρ h
    cases b with
    | true =>
      have hG := h.2 rfl
      simp only [PF.holds] at hG
      obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := hG
      obtain ⟨⟨m, hm⟩, -⟩ := walk_ends w h1
      obtain ⟨W, hW, hl, -, hw⟩ := walk_support hE w (hE _ hm).1
      refine ⟨W, hW, by simp only [weight]; omega, fun S hWS _ _ => iff_of_true ?_ rfl⟩
      simp only [PF.holds, sub_end]
      exact ⟨a, c, k, ha, hc, h1, h2, hw _ fun e he h1 h2 => mem_subE.2 ⟨he, hWS h1, hWS h2⟩⟩
    | false =>
      exact ⟨[], by simp, by simp, fun S _ _ _ => iff_of_false (fun h' => absurd (h.1 (route_mono h')) (by simp)) (by simp)⟩
  | within i x =>
    intro b ρ _ hρ h
    refine ⟨[], by simp, by simp, fun S _ hS hρ => ?_⟩
    rw [← h]
    simp only [PF.holds, sub_leafOf hS]
    exact ⟨fun ⟨a, h1, _, h2⟩ => ⟨a, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, hρ i a h1, h2⟩⟩
  | same i j => exact fun _ _ _ _ h => ⟨[], by simp, by simp, fun _ _ _ _ => h⟩
  | ex i x φ ih =>
    intro b ρ hs hρ h
    obtain ⟨rfl, hs⟩ := hs
    obtain ⟨a, ha, h⟩ := h.2 rfl
    obtain ⟨W, hW, hl, hw⟩ := ih true _ hs (env_update hρ ha.1) (iff_of_true h rfl)
    refine ⟨a :: W, List.cons_subset.2 ⟨ha.1, hW⟩, by simpa [weight] using hl, fun S hWS hS hρS => ?_⟩
    obtain ⟨haS, hWS⟩ := List.cons_subset.1 hWS
    exact iff_of_true ⟨a, (sub_leafOf hS).2 ⟨haS, ha⟩, (hw S hWS hS (env_update hρS haS)).2 rfl⟩ rfl
  | all i x φ ih =>
    intro b ρ hs hρ h
    obtain ⟨rfl, hs⟩ := hs
    have h : ¬ ∀ a, leafOf P G some x a → PF.holds P G some noBase (Function.update ρ i (some a)) φ :=
      fun h' => absurd (h.1 h') (by simp)
    push Not at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨W, hW, hl, hw⟩ := ih false _ hs (env_update hρ ha.1) (iff_of_false h (by simp))
    refine ⟨a :: W, List.cons_subset.2 ⟨ha.1, hW⟩, by simpa [weight] using hl, fun S hWS hS hρS => ?_⟩
    obtain ⟨haS, hWS⟩ := List.cons_subset.1 hWS
    exact iff_of_false (fun h' => absurd ((hw S hWS hS (env_update hρS haS)).1
      (h' a ((sub_leafOf hS).2 ⟨haS, ha⟩))) (by simp)) (by simp)
  | not φ ih =>
    intro b ρ hs hρ h
    simp only [PF.holds] at h
    obtain ⟨W, hW, hl, hw⟩ := ih (!b) ρ hs hρ (by cases b <;> simp_all)
    refine ⟨W, hW, by simp only [weight]; omega, fun S h1 h2 h3 => ?_⟩
    have := hw S h1 h2 h3
    simp only [PF.holds]
    cases b <;> simp_all
  | and φ ψ ih1 ih2 =>
    intro b ρ hs hρ h
    simp only [PF.holds] at h ⊢
    cases b with
    | true =>
      obtain ⟨h1, h2⟩ := h.2 rfl
      obtain ⟨W, hW, hl, hw⟩ := ih1 true ρ hs.1 hρ (iff_of_true h1 rfl)
      obtain ⟨W', hW', hl', hw'⟩ := ih2 true ρ hs.2 hρ (iff_of_true h2 rfl)
      refine ⟨W ++ W', List.append_subset.2 ⟨hW, hW'⟩, by simp only [weight, List.length_append]; omega,
        fun S h1 h2 h3 => ?_⟩
      obtain ⟨h1, h1'⟩ := List.append_subset.1 h1
      exact iff_of_true ⟨(hw S h1 h2 h3).2 rfl, (hw' S h1' h2 h3).2 rfl⟩ rfl
    | false =>
      by_cases h1 : PF.holds P G some noBase ρ φ
      · have h2 : ¬ PF.holds P G some noBase ρ ψ := fun h2 => absurd (h.1 ⟨h1, h2⟩) (by simp)
        obtain ⟨W, hW, hl, hw⟩ := ih2 false ρ hs.2 hρ (iff_of_false h2 (by simp))
        exact ⟨W, hW, by simp only [weight]; omega, fun S h1 h2 h3 =>
          iff_of_false (fun h' => absurd ((hw S h1 h2 h3).1 h'.2) (by simp)) (by simp)⟩
      · obtain ⟨W, hW, hl, hw⟩ := ih1 false ρ hs.1 hρ (iff_of_false h1 (by simp))
        exact ⟨W, hW, by simp only [weight]; omega, fun S h1 h2 h3 =>
          iff_of_false (fun h' => absurd ((hw S h1 h2 h3).1 h'.1) (by simp)) (by simp)⟩
  | or φ ψ ih1 ih2 =>
    intro b ρ hs hρ h
    simp only [PF.holds] at h ⊢
    cases b with
    | false =>
      have h1 : ¬ PF.holds P G some noBase ρ φ := fun h1 => absurd (h.1 (.inl h1)) (by simp)
      have h2 : ¬ PF.holds P G some noBase ρ ψ := fun h1 => absurd (h.1 (.inr h1)) (by simp)
      obtain ⟨W, hW, hl, hw⟩ := ih1 false ρ hs.1 hρ (iff_of_false h1 (by simp))
      obtain ⟨W', hW', hl', hw'⟩ := ih2 false ρ hs.2 hρ (iff_of_false h2 (by simp))
      refine ⟨W ++ W', List.append_subset.2 ⟨hW, hW'⟩, by simp only [weight, List.length_append]; omega,
        fun S h1 h2 h3 => ?_⟩
      obtain ⟨h1, h1'⟩ := List.append_subset.1 h1
      refine iff_of_false ?_ (by simp)
      rintro (h' | h')
      · exact absurd ((hw S h1 h2 h3).1 h') (by simp)
      · exact absurd ((hw' S h1' h2 h3).1 h') (by simp)
    | true =>
      rcases h.2 rfl with h1 | h1
      · obtain ⟨W, hW, hl, hw⟩ := ih1 true ρ hs.1 hρ (iff_of_true h1 rfl)
        exact ⟨W, hW, by simp only [weight]; omega, fun S h1 h2 h3 => iff_of_true (.inl ((hw S h1 h2 h3).2 rfl)) rfl⟩
      · obtain ⟨W, hW, hl, hw⟩ := ih2 true ρ hs.2 hρ (iff_of_true h1 rfl)
        exact ⟨W, hW, by simp only [weight]; omega, fun S h1 h2 h3 => iff_of_true (.inr ((hw S h1 h2 h3).2 rfl)) rfl⟩

theorem sided_exact {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) (b : Bool)
    (hs : Sided 1 b φ) : ∃ W : List ℕ, W ⊆ G.leaves ∧ W.length ≤ weight φ ∧ ∀ S, W ⊆ S → S ⊆ G.leaves →
      (PF.holds P (sub G S) some noBase Env.empty φ ↔ PF.holds P G some noBase Env.empty φ) := by
  have he : ∀ (S : List ℕ) (i a : ℕ), Env.empty i = some a → a ∈ S := fun _ _ _ h => by simp [Env.empty] at h
  by_cases h : PF.holds P G some noBase Env.empty φ ↔ b = true
  · obtain ⟨W, hW, hl, hw⟩ := persist hE φ b _ hs (he _) h
    exact ⟨W, hW, hl, fun S h1 h2 => (hw S h1 h2 (he _)).trans h.symm⟩
  · refine ⟨[], by simp, by simp, fun S _ hS => ?_⟩
    have := mt (reflect hS φ b _ hs (he _)) h
    tauto

theorem mixed_exact {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim)
    (hs : Mixed 1 φ) : ∃ W : List ℕ, W ⊆ G.leaves ∧ W.length ≤ weight φ ∧ ∀ S, W ⊆ S → S ⊆ G.leaves →
      (PF.holds P (sub G S) some noBase Env.empty φ ↔ PF.holds P G some noBase Env.empty φ) := by
  induction φ with
  | tt => exact sided_exact hE _ true trivial
  | ff => exact sided_exact hE _ true trivial
  | base e => exact e.elim
  | reach s t ℓ => exact sided_exact hE _ true (by cases s <;> cases t <;> simp [Sided])
  | within i x => exact sided_exact hE _ true trivial
  | same i j => exact sided_exact hE _ true trivial
  | ex i x φ => exact sided_exact hE _ true ⟨rfl, hs⟩
  | all i x φ => exact sided_exact hE _ false ⟨rfl, hs⟩
  | not φ ih =>
    obtain ⟨W, hW, hl, hw⟩ := ih hs
    exact ⟨W, hW, by simp only [weight]; omega, fun S h1 h2 => not_congr (hw S h1 h2)⟩
  | and φ ψ ih1 ih2 =>
    obtain ⟨W, hW, hl, hw⟩ := ih1 hs.1
    obtain ⟨W', hW', hl', hw'⟩ := ih2 hs.2
    refine ⟨W ++ W', List.append_subset.2 ⟨hW, hW'⟩, by simp only [weight, List.length_append]; omega, fun S h1 h2 => ?_⟩
    obtain ⟨h1, h1'⟩ := List.append_subset.1 h1
    exact and_congr (hw S h1 h2) (hw' S h1' h2)
  | or φ ψ ih1 ih2 =>
    obtain ⟨W, hW, hl, hw⟩ := ih1 hs.1
    obtain ⟨W', hW', hl', hw'⟩ := ih2 hs.2
    refine ⟨W ++ W', List.append_subset.2 ⟨hW, hW'⟩, by simp only [weight, List.length_append]; omega, fun S h1 h2 => ?_⟩
    obtain ⟨h1, h1'⟩ := List.append_subset.1 h1
    exact or_congr (hw S h1 h2) (hw' S h1' h2)

theorem pick {α : Type} (n : ℕ) (L : List ℕ) (p : α → List ℕ → Prop) (hm : ∀ x R R', R ⊆ R' → p x R → p x R') :
    ∀ l : List α, (∀ x ∈ l, ∃ R : List ℕ, R ⊆ L ∧ R.length ≤ n ∧ p x R) →
      ∃ R : List ℕ, R ⊆ L ∧ R.length ≤ n * l.length ∧ ∀ x ∈ l, p x R
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | x :: l, h => by
    obtain ⟨R, h1, h2, h3⟩ := h x (by simp)
    obtain ⟨R', h1', h2', h3'⟩ := pick n L p hm l fun y hy => h y (by simp [hy])
    refine ⟨R ++ R', List.append_subset.2 ⟨h1, h1'⟩, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.mul_add]; omega
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hm _ _ _ (List.subset_append_left _ _) h3
      · exact hm _ _ _ (List.subset_append_right _ _) (h3' y hy)

theorem goal {P : Pres} {G : Comp} (hG : P.Completes G) {φ : Claim} (hφ : Mixed 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ weight φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  obtain ⟨W, hW, hWl, hw⟩ := mixed_exact (P := P) hG.edges φ hφ
  obtain ⟨R, hR, hRl, hr⟩ := pick 1 G.leaves (fun x R => x ∉ P.unsettled → ∃ a ∈ R, P.den G x a)
    (fun x R R' h hp hx => (hp hx).imp fun a ha => ⟨h ha.1, ha.2⟩) P.refs (fun x hx => by
      by_cases hu : x ∈ P.unsettled
      · exact ⟨[], by simp, by simp, fun h => absurd hu h⟩
      · obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
        exact ⟨[a], by simpa using ha, by simp, fun _ => ⟨a, by simp, hd⟩⟩)
  obtain ⟨K, hK, hKl, hk⟩ := pick 2 G.leaves
    (fun (e : Edge) R => ∃ f ∈ G.E, f.1 ∈ R ∧ f.2 ∈ R ∧ P.den G e.1 f.1 ∧ P.den G e.2 f.2)
    (fun x R R' h ⟨f, hf, h1, h2, h3⟩ => ⟨f, hf, h h1, h h2, h3⟩) P.known (fun e he => by
      obtain ⟨f, hf, hd⟩ := hG.kn e he
      obtain ⟨h1, h2⟩ := hG.edges f hf
      exact ⟨[f.1, f.2], by simp [h1, h2], by simp, f, hf, by simp, by simp, hd⟩)
  have hS : W ++ R ++ K ⊆ G.leaves := List.append_subset.2 ⟨List.append_subset.2 ⟨hW, hR⟩, hK⟩
  refine ⟨sub G (W ++ R ++ K), ⟨fun e he => (mem_subE.1 he).2, fun a ha => hG.own a (hS ha), fun x hx hu => ?_,
    fun e he => hG.lic e (mem_subE.1 he).1, fun e he => ?_⟩, ?_, hw _ (fun a ha => by simp [ha]) hS⟩
  · obtain ⟨a, ha, hd⟩ := hr x hx hu
    exact ⟨a, by show a ∈ W ++ R ++ K; simp [ha], hd⟩
  · obtain ⟨f, hf, h1, h2, hd⟩ := hk e he
    exact ⟨f, mem_subE.2 ⟨hf, by simp [h1], by simp [h2]⟩, hd⟩
  · show (W ++ R ++ K).length ≤ _
    simp only [List.length_append]; omega

end Task
