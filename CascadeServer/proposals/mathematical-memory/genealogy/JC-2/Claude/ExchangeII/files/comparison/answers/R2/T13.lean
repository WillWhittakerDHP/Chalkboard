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

/-- The part of a completion on the leaves `S`. -/
def ind (G : Comp) (S : List ℕ) : Comp := ⟨S, G.owner, G.E.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)⟩

theorem mem_ind (G : Comp) (S : List ℕ) (e : Edge) : e ∈ (ind G S).E ↔ e ∈ G.E ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [ind]

theorem end_ind (P : Pres) (G : Comp) (S : List ℕ) (ρ : Env) (s : End) :
    End.mem P (ind G S) some ρ s = End.mem P G some ρ s := by cases s <;> rfl

theorem reach_up {P : Pres} {G : Comp} {S : List ℕ} {ρ : Env} {s t : End} {ℓ : ℕ}
    (h : PF.holds P (ind G S) some noBase ρ (.reach s t ℓ)) : PF.holds P G some noBase ρ (.reach s t ℓ) := by
  simp only [PF.holds, end_ind] at h ⊢
  obtain ⟨a, c, k, h1, h2, h3, h4, w⟩ := h
  exact ⟨a, c, k, h1, h2, h3, h4, w.mono fun e he => ((mem_ind _ _ _).1 he).1⟩

theorem walk_small {E : List Edge} {L : List ℕ} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) {k a b : ℕ}
    (w : Walk E k a b) (ha : a ∈ L) : ∃ S ⊆ L, S.length ≤ k + 1 ∧ a ∈ S ∧
      ∀ E' : List Edge, (∀ e ∈ E, e.1 ∈ S → e.2 ∈ S → e ∈ E') → Walk E' k a b := by
  induction w with
  | nil a => exact ⟨[a], by simpa using ha, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b he w ih =>
    obtain ⟨S, hS, hl, hm, h⟩ := ih (hE _ he).2
    refine ⟨a :: S, List.cons_subset.2 ⟨ha, hS⟩, by simpa using hl, by simp, fun E' hE' => ?_⟩
    exact .cons (hE' _ he (by simp) (by simp [hm])) (h E' fun e h1 h2 h3 => hE' e h1 (by simp [h2]) (by simp [h3]))

theorem reach_down {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) {ρ : Env} {s t : End}
    {ℓ : ℕ} (h : PF.holds P G some noBase ρ (.reach s t ℓ)) : ∃ S ⊆ G.leaves, S.length ≤ ℓ + 1 ∧
      ∀ S', S ⊆ S' → PF.holds P (ind G S') some noBase ρ (.reach s t ℓ) := by
  simp only [PF.holds, end_ind] at h ⊢
  obtain ⟨a, c, k, h1, h2, h3, h4, w⟩ := h
  obtain ⟨⟨m, hm⟩, -⟩ := walk_ends w h3
  obtain ⟨S, hS, hl, -, hw⟩ := walk_small hE w (hE _ hm).1
  exact ⟨S, hS, by omega, fun S' hS' => ⟨a, c, k, h1, h2, h3, h4,
    hw _ fun e he h5 h6 => (mem_ind _ _ _).2 ⟨he, hS' h5, hS' h6⟩⟩⟩

theorem up {P : Pres} {G : Comp} {S : List ℕ} (hS : S ⊆ G.leaves) : ∀ (φ : Claim) (b : Bool) (ρ : Env),
    Sided 1 b φ → (∀ i a, ρ i = some a → a ∈ S) → (PF.holds P (ind G S) some noBase ρ φ ↔ b = true) →
      (PF.holds P G some noBase ρ φ ↔ b = true)
  | .tt, b, ρ, _, _, h => h
  | .ff, b, ρ, _, _, h => h
  | .base e, _, _, _, _, _ => e.elim
  | .same i j, b, ρ, _, _, h => h
  | .within i x, b, ρ, _, hρ, h => by
    rw [← h]
    exact ⟨fun ⟨a, ha, hl, hd⟩ => ⟨a, ha, hρ i a ha, hd⟩, fun ⟨a, ha, hl, hd⟩ => ⟨a, ha, hS hl, hd⟩⟩
  | .reach s t ℓ, true, ρ, _, _, h => iff_of_true (reach_up (h.2 rfl)) rfl
  | .reach s t ℓ, false, ρ, hs, hρ, h => by
    refine iff_of_false (fun hr => absurd (h.1 ?_) (by simp)) (by simp)
    rcases s with xs | i <;> rcases t with ys | j <;> simp [Sided] at hs
    simp only [PF.holds] at hr ⊢
    obtain ⟨a, c, k, h1, h2, h3, h4, w⟩ := hr
    obtain rfl : k = 1 := by omega
    refine ⟨a, c, 1, h1, h2, h3, h4, ?_⟩
    cases w with
    | cons he w =>
      cases w
      exact .cons ((mem_ind _ _ _).2 ⟨he, hρ i _ h1, hρ j _ h2⟩) (.nil _)
  | .ex i x φ, b, ρ, hs, hρ, h => by
    obtain ⟨rfl, hs⟩ := hs
    obtain ⟨a, ha, hh⟩ := h.2 rfl
    refine iff_of_true ⟨a, ⟨hS ha.1, ha.2⟩, (up hS φ true _ hs ?_ (iff_of_true hh rfl)).2 rfl⟩ rfl
    intro j c hj
    by_cases hji : j = i
    · subst hji; simp at hj; exact hj ▸ ha.1
    · rw [Function.update_of_ne hji] at hj; exact hρ j c hj
  | .all i x φ, b, ρ, hs, hρ, h => by
    obtain ⟨rfl, hs⟩ := hs
    refine iff_of_false (fun hh => absurd (h.1 ?_) (by simp)) (by simp)
    intro a ha
    by_contra hn
    refine absurd ((up hS φ false _ hs ?_ (iff_of_false hn (by simp))).1 (hh a ⟨hS ha.1, ha.2⟩)) (by simp)
    intro j c hj
    by_cases hji : j = i
    · subst hji; simp at hj; exact hj ▸ ha.1
    · rw [Function.update_of_ne hji] at hj; exact hρ j c hj
  | .not φ, b, ρ, hs, hρ, h => by
    have := up (P := P) hS φ (!b) ρ hs hρ (by simp only [PF.holds] at h; cases b <;> simp_all)
    simp only [PF.holds]; cases b <;> simp_all
  | .and φ ψ, b, ρ, hs, hρ, h => by
    have h1 := up (P := P) hS φ b ρ hs.1 hρ
    have h2 := up (P := P) hS ψ b ρ hs.2 hρ
    simp only [PF.holds] at h ⊢; cases b <;> simp_all <;> tauto
  | .or φ ψ, b, ρ, hs, hρ, h => by
    have h1 := up (P := P) hS φ b ρ hs.1 hρ
    have h2 := up (P := P) hS ψ b ρ hs.2 hρ
    simp only [PF.holds] at h ⊢; cases b <;> simp_all <;> tauto

theorem down {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) : ∀ (φ : Claim) (b : Bool)
    (ρ : Env), Sided 1 b φ → (PF.holds P G some noBase ρ φ ↔ b = true) →
      ∃ S ⊆ G.leaves, S.length ≤ weight φ ∧ ∀ S', S ⊆ S' → S' ⊆ G.leaves →
        (PF.holds P (ind G S') some noBase ρ φ ↔ b = true)
  | .tt, b, ρ, _, h => ⟨[], by simp, by simp, fun _ _ _ => h⟩
  | .ff, b, ρ, _, h => ⟨[], by simp, by simp, fun _ _ _ => h⟩
  | .base e, _, _, _, _ => e.elim
  | .same i j, b, ρ, _, h => ⟨[], by simp, by simp, fun _ _ _ => h⟩
  | .within i x, true, ρ, _, h => by
    obtain ⟨a, ha, hl, hd⟩ := h.2 rfl
    exact ⟨[a], by simpa using hl, by simp [weight], fun S' h' _ => iff_of_true ⟨a, ha, h' (by simp), hd⟩ rfl⟩
  | .within i x, false, ρ, _, h => ⟨[], by simp, by simp, fun S' _ hS' => iff_of_false
      (fun ⟨a, ha, hl, hd⟩ => absurd (h.1 ⟨a, ha, hS' hl, hd⟩) (by simp)) (by simp)⟩
  | .reach s t ℓ, true, ρ, _, h => by
    obtain ⟨S, h1, h2, h3⟩ := reach_down hE (h.2 rfl)
    exact ⟨S, h1, h2, fun S' h' _ => iff_of_true (h3 S' h') rfl⟩
  | .reach s t ℓ, false, ρ, _, h => ⟨[], by simp, by simp, fun S' _ _ => iff_of_false
      (fun hr => absurd (h.1 (reach_up hr)) (by simp)) (by simp)⟩
  | .ex i x φ, b, ρ, hs, h => by
    obtain ⟨rfl, hs⟩ := hs
    obtain ⟨a, ha, hh⟩ := h.2 rfl
    obtain ⟨S, h1, h2, h3⟩ := down hE φ true _ hs (iff_of_true hh rfl)
    refine ⟨a :: S, List.cons_subset.2 ⟨ha.1, h1⟩, by simpa [weight] using h2, fun S' h' hL => ?_⟩
    rw [List.cons_subset] at h'
    exact iff_of_true ⟨a, ⟨h'.1, ha.2⟩, (h3 S' h'.2 hL).2 rfl⟩ rfl
  | .all i x φ, b, ρ, hs, h => by
    obtain ⟨rfl, hs⟩ := hs
    have hn : ¬ ∀ a, leafOf P G some x a → PF.holds P G some noBase (Function.update ρ i (some a)) φ :=
      fun hh => absurd (h.1 hh) (by simp)
    push Not at hn
    obtain ⟨a, ha, hh⟩ := hn
    obtain ⟨S, h1, h2, h3⟩ := down hE φ false _ hs (iff_of_false hh (by simp))
    refine ⟨a :: S, List.cons_subset.2 ⟨ha.1, h1⟩, by simpa [weight] using h2, fun S' h' hL => ?_⟩
    rw [List.cons_subset] at h'
    exact iff_of_false (fun hh => absurd ((h3 S' h'.2 hL).1 (hh a ⟨h'.1, ha.2⟩)) (by simp)) (by simp)
  | .not φ, b, ρ, hs, h => by
    obtain ⟨S, h1, h2, h3⟩ := down (P := P) hE φ (!b) ρ hs (by simp only [PF.holds] at h; cases b <;> simp_all)
    refine ⟨S, h1, by simp only [weight]; omega, fun S' h' hL => ?_⟩
    have := h3 S' h' hL
    simp only [PF.holds]; cases b <;> simp_all
  | .and φ ψ, true, ρ, hs, h => by
    obtain ⟨S, h1, h2, h3⟩ := down hE φ true ρ hs.1 (iff_of_true (h.2 rfl).1 rfl)
    obtain ⟨T, k1, k2, k3⟩ := down hE ψ true ρ hs.2 (iff_of_true (h.2 rfl).2 rfl)
    refine ⟨S ++ T, List.append_subset.2 ⟨h1, k1⟩, by simp only [weight, List.length_append]; omega, fun S' h' hL => ?_⟩
    rw [List.append_subset] at h'
    exact iff_of_true ⟨(h3 S' h'.1 hL).2 rfl, (k3 S' h'.2 hL).2 rfl⟩ rfl
  | .and φ ψ, false, ρ, hs, h => by
    by_cases hp : PF.holds P G some noBase ρ φ
    · obtain ⟨T, k1, k2, k3⟩ := down hE ψ false ρ hs.2 (iff_of_false (fun hq => absurd (h.1 ⟨hp, hq⟩) (by simp)) (by simp))
      exact ⟨T, k1, by simp only [weight]; omega, fun S' h' hL =>
        iff_of_false (fun hq => absurd ((k3 S' h' hL).1 hq.2) (by simp)) (by simp)⟩
    · obtain ⟨T, k1, k2, k3⟩ := down hE φ false ρ hs.1 (iff_of_false hp (by simp))
      exact ⟨T, k1, by simp only [weight]; omega, fun S' h' hL =>
        iff_of_false (fun hq => absurd ((k3 S' h' hL).1 hq.1) (by simp)) (by simp)⟩
  | .or φ ψ, false, ρ, hs, h => by
    obtain ⟨S, h1, h2, h3⟩ := down hE φ false ρ hs.1 (iff_of_false (fun hp => absurd (h.1 (.inl hp)) (by simp)) (by simp))
    obtain ⟨T, k1, k2, k3⟩ := down hE ψ false ρ hs.2 (iff_of_false (fun hp => absurd (h.1 (.inr hp)) (by simp)) (by simp))
    refine ⟨S ++ T, List.append_subset.2 ⟨h1, k1⟩, by simp only [weight, List.length_append]; omega, fun S' h' hL => ?_⟩
    rw [List.append_subset] at h'
    refine iff_of_false ?_ (by simp)
    rintro (hq | hq)
    · exact absurd ((h3 S' h'.1 hL).1 hq) (by simp)
    · exact absurd ((k3 S' h'.2 hL).1 hq) (by simp)
  | .or φ ψ, true, ρ, hs, h => by
    rcases h.2 rfl with hp | hp
    · obtain ⟨T, k1, k2, k3⟩ := down hE φ true ρ hs.1 (iff_of_true hp rfl)
      exact ⟨T, k1, by simp only [weight]; omega, fun S' h' hL => iff_of_true (.inl ((k3 S' h' hL).2 rfl)) rfl⟩
    · obtain ⟨T, k1, k2, k3⟩ := down hE ψ true ρ hs.2 (iff_of_true hp rfl)
      exact ⟨T, k1, by simp only [weight]; omega, fun S' h' hL => iff_of_true (.inr ((k3 S' h' hL).2 rfl)) rfl⟩

theorem mixed {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) : ∀ (φ : Claim), Mixed 1 φ →
    ∃ S ⊆ G.leaves, S.length ≤ weight φ ∧ ∀ S', S ⊆ S' → S' ⊆ G.leaves →
      (Claim.holds P (ind G S') Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  have he : ∀ (S : List ℕ) i a, Env.empty i = some a → a ∈ S := fun S i a h => by simp [Env.empty] at h
  have pos : ∀ (φ : Claim) (b : Bool), Sided 1 b φ → ∃ S ⊆ G.leaves, S.length ≤ weight φ ∧ ∀ S', S ⊆ S' →
      S' ⊆ G.leaves → (Claim.holds P (ind G S') Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
    intro φ b hs
    by_cases h : PF.holds P G some noBase Env.empty φ ↔ b = true
    · obtain ⟨S, h1, h2, h3⟩ := down hE φ b _ hs h
      exact ⟨S, h1, h2, fun S' h' hL => (h3 S' h' hL).trans h.symm⟩
    · refine ⟨[], by simp, by simp, fun S' _ hL => ?_⟩
      have h' := mt (up (P := P) hL φ b _ hs (he S')) h
      unfold Claim.holds
      tauto
  intro φ
  induction φ with
  | tt => exact fun _ => pos .tt true trivial
  | ff => exact fun _ => pos .ff true trivial
  | base e => exact e.elim
  | within i x => exact fun _ => pos (.within i x) true trivial
  | same i j => exact fun _ => pos (.same i j) true trivial
  | reach s t ℓ => exact fun _ => pos (.reach s t ℓ) true (by cases s <;> cases t <;> simp [Sided])
  | ex i x φ => exact fun h => pos (.ex i x φ) true ⟨rfl, h⟩
  | all i x φ => exact fun h => pos (.all i x φ) false ⟨rfl, h⟩
  | not φ ih =>
    intro h
    obtain ⟨S, h1, h2, h3⟩ := ih h
    exact ⟨S, h1, by simp only [weight]; omega, fun S' h' hL => not_congr (h3 S' h' hL)⟩
  | and φ ψ ih ih' =>
    intro h
    obtain ⟨S, h1, h2, h3⟩ := ih h.1
    obtain ⟨T, k1, k2, k3⟩ := ih' h.2
    refine ⟨S ++ T, List.append_subset.2 ⟨h1, k1⟩, by simp only [weight, List.length_append]; omega, fun S' h' hL => ?_⟩
    rw [List.append_subset] at h'
    exact and_congr (h3 S' h'.1 hL) (k3 S' h'.2 hL)
  | or φ ψ ih ih' =>
    intro h
    obtain ⟨S, h1, h2, h3⟩ := ih h.1
    obtain ⟨T, k1, k2, k3⟩ := ih' h.2
    refine ⟨S ++ T, List.append_subset.2 ⟨h1, k1⟩, by simp only [weight, List.length_append]; omega, fun S' h' hL => ?_⟩
    rw [List.append_subset] at h'
    exact or_congr (h3 S' h'.1 hL) (k3 S' h'.2 hL)

theorem goal {P : Pres} {G : Comp} (hG : P.Completes G) {φ : Claim} (hφ : Mixed 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ weight φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  have hL := hG.edges
  obtain ⟨S, hS, hl, h⟩ := mixed hG.edges φ hφ
  have h1 : ∀ l : List ℕ, (∀ x ∈ l, x ∈ P.refs) → ∃ A : List ℕ, A ⊆ G.leaves ∧ A.length ≤ l.length ∧
      ∀ x ∈ l, x ∉ P.unsettled → ∃ a ∈ A, P.den G x a := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], by simp, le_rfl, by simp⟩
    | cons x l ih =>
      intro hl
      obtain ⟨A, hA, hlen, h⟩ := ih fun y hy => hl y (by simp [hy])
      by_cases hx : x ∈ P.unsettled
      · refine ⟨A, hA, by simp; omega, fun y hy hu => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [absurd hx hu, h y hy hu]
      · obtain ⟨a, ha, hd⟩ := hG.pres x (hl x (by simp)) hx
        refine ⟨a :: A, List.cons_subset.2 ⟨ha, hA⟩, by simpa using hlen, fun y hy hu => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, by simp, hd⟩
        · obtain ⟨b, hb, hd⟩ := h y hy hu; exact ⟨b, by simp [hb], hd⟩
  have h2 : ∀ l : List Edge, (∀ x ∈ l, x ∈ P.known) → ∃ A : List ℕ, A ⊆ G.leaves ∧ A.length ≤ 2 * l.length ∧
      ∀ e ∈ l, ∃ f ∈ G.E, (f.1 ∈ A ∧ f.2 ∈ A) ∧ P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], by simp, le_rfl, by simp⟩
    | cons x l ih =>
      intro hl
      obtain ⟨A, hA, hlen, h⟩ := ih fun y hy => hl y (by simp [hy])
      obtain ⟨f, hf, hd⟩ := hG.kn x (hl x (by simp))
      refine ⟨f.1 :: f.2 :: A, List.cons_subset.2 ⟨(hL f hf).1, List.cons_subset.2 ⟨(hL f hf).2, hA⟩⟩,
        by simp; omega, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨f, hf, by simp, hd⟩
      · obtain ⟨g, hg, hm, hd⟩ := h y hy
        exact ⟨g, hg, by simp [hm.1, hm.2], hd⟩
  obtain ⟨A, hA, hAl, hA'⟩ := h1 P.refs fun _ h => h
  obtain ⟨B, hB, hBl, hB'⟩ := h2 P.known fun _ h => h
  have hsub : S ++ A ++ B ⊆ G.leaves := List.append_subset.2 ⟨List.append_subset.2 ⟨hS, hA⟩, hB⟩
  refine ⟨ind G (S ++ A ++ B), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun e he => ((mem_ind _ _ _).1 he).2
  · exact fun a ha => hG.own a (hsub ha)
  · intro x hx hu
    obtain ⟨a, ha, hd⟩ := hA' x hx hu
    exact ⟨a, by simp [ind, ha], hd⟩
  · exact fun e he => hG.lic e ((mem_ind _ _ _).1 he).1
  · intro e he
    obtain ⟨f, hf, hm, hd⟩ := hB' e he
    exact ⟨f, (mem_ind _ _ _).2 ⟨hf, by simp [hm.1], by simp [hm.2]⟩, hd⟩
  · simp only [ind, List.length_append]; omega
  · exact h _ (by intro x hx; simp [hx]) hsub

end Task

#print axioms Task.goal
