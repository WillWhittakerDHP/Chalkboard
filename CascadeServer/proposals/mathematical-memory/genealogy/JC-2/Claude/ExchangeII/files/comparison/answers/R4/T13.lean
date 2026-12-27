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

def sub (G : Comp) (S : List ℕ) : Comp :=
  ⟨S, G.owner, G.E.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)⟩

theorem mem_sub {G : Comp} {S : List ℕ} {e : Edge} : e ∈ (sub G S).E ↔ e ∈ G.E ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [sub]

def In (ρ : Env) (S : List ℕ) : Prop := ∀ i a, ρ i = some a → a ∈ S

theorem In.update {ρ : Env} {S : List ℕ} (h : In ρ S) {i a : ℕ} (ha : a ∈ S) : In (Function.update ρ i (some a)) S := by
  intro j b hj
  by_cases e : j = i
  · subst e; rw [Function.update_self] at hj; cases hj; exact ha
  · rw [Function.update_of_ne e] at hj; exact h j b hj

theorem walk_sub {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) {k a b : ℕ}
    (w : Walk G.E k a b) (ha : a ∈ G.leaves) : ∃ W ⊆ G.leaves, W.length ≤ k + 1 ∧
      ∀ S, W ⊆ S → Walk (sub G S).E k a b ∧ a ∈ W := by
  induction w with
  | nil a =>
    exact ⟨[a], by simpa using ha, by simp, fun _ _ => ⟨.nil a, by simp⟩⟩
  | @cons k a m b he _ ih =>
    obtain ⟨W, hW, hl, hw⟩ := ih (hE _ he).2
    refine ⟨a :: W, List.cons_subset.2 ⟨ha, hW⟩, by simp; omega, fun S hS => ?_⟩
    have h' := hw S (List.subset_of_cons_subset hS)
    refine ⟨.cons (mem_sub.2 ⟨he, hS List.mem_cons_self, hS (List.mem_cons_of_mem _ h'.2)⟩) h'.1, List.mem_cons_self⟩

theorem mem_end (P : Pres) (G : Comp) (S : List ℕ) (ρ : Env) (s : End) (a : ℕ) :
    End.mem P (sub G S) some ρ s a ↔ End.mem P G some ρ s a := by
  cases s <;> exact Iff.rfl

theorem reach_down {P : Pres} {G : Comp} {S : List ℕ} {ρ : Env} {s t : End} {ℓ : ℕ}
    (h : Claim.holds P (sub G S) ρ (.reach s t ℓ)) : Claim.holds P G ρ (.reach s t ℓ) := by
  obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
  exact ⟨a, c, k, (mem_end ..).1 ha, (mem_end ..).1 hc, h1, h2, w.mono fun e he => (mem_sub.1 he).1⟩

theorem reach_wit {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (ρ : Env) (s t : End) (ℓ : ℕ) :
    ∃ W ⊆ G.leaves, W.length ≤ ℓ + 1 ∧ ∀ S, W ⊆ S →
      Claim.holds P G ρ (.reach s t ℓ) → Claim.holds P (sub G S) ρ (.reach s t ℓ) := by
  by_cases h : Claim.holds P G ρ (.reach s t ℓ)
  · obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
    have hal : a ∈ G.leaves := by
      cases w with
      | nil => omega
      | cons he _ => exact (hE _ he).1
    obtain ⟨W, hW, hl, hw⟩ := walk_sub hE w hal
    exact ⟨W, hW, by omega, fun S hS _ => ⟨a, c, k, (mem_end ..).2 ha, (mem_end ..).2 hc, h1, h2, (hw S hS).1⟩⟩
  · exact ⟨[], List.nil_subset _, by simp, fun _ _ c => absurd c h⟩

theorem within_iff {P : Pres} {G : Comp} {S : List ℕ} (hS : S ⊆ G.leaves) {ρ : Env} (hρ : In ρ S) (i x : ℕ) :
    Claim.holds P (sub G S) ρ (.within i x) ↔ Claim.holds P G ρ (.within i x) := by
  simp only [Claim.holds, PF.holds]
  refine exists_congr fun a => and_congr_right fun ha => ?_
  exact ⟨fun h => ⟨hS h.1, h.2⟩, fun h => ⟨hρ i a ha, h.2⟩⟩

theorem up {P : Pres} {G : Comp} (φ : Claim) : ∀ (b : Bool), Sided 1 b φ → ∀ S, S ⊆ G.leaves → ∀ ρ, In ρ S →
    (b = true → Claim.holds P (sub G S) ρ φ → Claim.holds P G ρ φ) ∧
    (b = false → Claim.holds P G ρ φ → Claim.holds P (sub G S) ρ φ) := by
  induction φ with
  | tt => intro b _ S _ ρ _; exact ⟨fun _ h => h, fun _ h => h⟩
  | ff => intro b _ S _ ρ _; exact ⟨fun _ h => h, fun _ h => h⟩
  | base e => exact e.elim
  | within i x => intro b _ S hS ρ hρ; exact ⟨fun _ => (within_iff hS hρ i x).1, fun _ => (within_iff hS hρ i x).2⟩
  | same i j => intro b _ S _ ρ _; exact ⟨fun _ h => h, fun _ h => h⟩
  | reach s t ℓ =>
    intro b hb S _ ρ hρ
    refine ⟨fun _ => reach_down, fun e h => ?_⟩
    subst e
    cases s with
    | names xs => cases t <;> simp [Sided] at hb
    | var i =>
      cases t with
      | names xs => simp [Sided] at hb
      | var j =>
        have hℓ : ℓ ≤ 1 := by simpa [Sided] using hb
        obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
        have hk : k = 1 := by omega
        subst hk
        cases w with
        | cons he w' =>
          cases w'
          refine ⟨a, c, 1, (mem_end ..).2 ha, (mem_end ..).2 hc, h1, h2,
            .cons (mem_sub.2 ⟨he, hρ i a ha, hρ j c hc⟩) (.nil _)⟩
  | ex i x φ ih =>
    intro b hb S hS ρ hρ
    obtain ⟨rfl, hb⟩ := hb
    refine ⟨fun _ h => ?_, fun e => by cases e⟩
    obtain ⟨a, ⟨ha, hd⟩, h⟩ := h
    exact ⟨a, ⟨hS ha, hd⟩, (ih true hb S hS _ (hρ.update ha)).1 rfl h⟩
  | all i x φ ih =>
    intro b hb S hS ρ hρ
    obtain ⟨rfl, hb⟩ := hb
    refine ⟨fun e => (by cases e), fun _ h a ⟨ha, hd⟩ => ?_⟩
    exact (ih false hb S hS _ (hρ.update ha)).2 rfl (h a ⟨hS ha, hd⟩)
  | not φ ih =>
    intro b hb S hS ρ hρ
    have := ih (!b) hb S hS ρ hρ
    exact ⟨fun e h c => h (this.2 (by simp [e]) c), fun e h c => h (this.1 (by simp [e]) c)⟩
  | and φ ψ ih1 ih2 =>
    intro b hb S hS ρ hρ
    have h1 := ih1 b hb.1 S hS ρ hρ
    have h2 := ih2 b hb.2 S hS ρ hρ
    exact ⟨fun e h => ⟨h1.1 e h.1, h2.1 e h.2⟩, fun e h => ⟨h1.2 e h.1, h2.2 e h.2⟩⟩
  | or φ ψ ih1 ih2 =>
    intro b hb S hS ρ hρ
    have h1 := ih1 b hb.1 S hS ρ hρ
    have h2 := ih2 b hb.2 S hS ρ hρ
    exact ⟨fun e h => h.imp (h1.1 e) (h2.1 e), fun e h => h.imp (h1.2 e) (h2.2 e)⟩

theorem wit {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) :
    ∀ (b : Bool), Sided 1 b φ → ∀ ρ, ∃ W ⊆ G.leaves, W.length ≤ weight φ ∧ ∀ S, S ⊆ G.leaves → W ⊆ S → In ρ S →
      (b = true → Claim.holds P G ρ φ → Claim.holds P (sub G S) ρ φ) ∧
      (b = false → Claim.holds P (sub G S) ρ φ → Claim.holds P G ρ φ) := by
  induction φ with
  | tt => intro b _ ρ; exact ⟨[], List.nil_subset _, Nat.zero_le _, fun S _ _ _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | ff => intro b _ ρ; exact ⟨[], List.nil_subset _, Nat.zero_le _, fun S _ _ _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | base e => exact e.elim
  | within i x =>
    intro b _ ρ
    exact ⟨[], List.nil_subset _, Nat.zero_le _, fun S hS _ hρ =>
      ⟨fun _ => (within_iff hS hρ i x).2, fun _ => (within_iff hS hρ i x).1⟩⟩
  | same i j => intro b _ ρ; exact ⟨[], List.nil_subset _, Nat.zero_le _, fun S _ _ _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | reach s t ℓ =>
    intro b _ ρ
    obtain ⟨W, hW, hl, h⟩ := reach_wit (P := P) hE ρ s t ℓ
    exact ⟨W, hW, hl, fun S _ hWS _ => ⟨fun _ => h S hWS, fun _ => reach_down⟩⟩
  | ex i x φ ih =>
    intro b hb ρ
    obtain ⟨rfl, hb⟩ := hb
    by_cases h : Claim.holds P G ρ (.ex i x φ)
    · obtain ⟨a, ⟨ha, hd⟩, h⟩ := h
      obtain ⟨W, hW, hl, hw⟩ := ih true hb (Function.update ρ i (some a))
      refine ⟨a :: W, List.cons_subset.2 ⟨ha, hW⟩, by simp [weight]; omega, fun S hS hWS hρ => ⟨fun _ _ => ?_, fun e => by cases e⟩⟩
      have haS : a ∈ S := hWS List.mem_cons_self
      exact ⟨a, ⟨haS, hd⟩, (hw S hS (List.subset_of_cons_subset hWS) (hρ.update haS)).1 rfl h⟩
    · exact ⟨[], List.nil_subset _, Nat.zero_le _, fun S _ _ _ => ⟨fun _ c => absurd c h, fun e => by cases e⟩⟩
  | all i x φ ih =>
    intro b hb ρ
    obtain ⟨rfl, hb⟩ := hb
    by_cases h : Claim.holds P G ρ (.all i x φ)
    · exact ⟨[], List.nil_subset _, Nat.zero_le _, fun S _ _ _ => ⟨fun e => (by cases e), fun _ _ => h⟩⟩
    · have h' : ∃ a, leafOf P G some x a ∧ ¬ Claim.holds P G (Function.update ρ i (some a)) φ := by
        by_contra c
        exact h fun a ha => by_contra fun d => c ⟨a, ha, d⟩
      obtain ⟨a, ⟨ha, hd⟩, hn⟩ := h'
      obtain ⟨W, hW, hl, hw⟩ := ih false hb (Function.update ρ i (some a))
      refine ⟨a :: W, List.cons_subset.2 ⟨ha, hW⟩, by simp [weight]; omega, fun S hS hWS hρ => ⟨fun e => (by cases e), fun _ c => ?_⟩⟩
      have haS : a ∈ S := hWS List.mem_cons_self
      exact absurd ((hw S hS (List.subset_of_cons_subset hWS) (hρ.update haS)).2 rfl (c a ⟨haS, hd⟩)) hn
  | not φ ih =>
    intro b hb ρ
    obtain ⟨W, hW, hl, hw⟩ := ih (!b) hb ρ
    refine ⟨W, hW, by simp [weight]; omega, fun S hS hWS hρ => ?_⟩
    have := hw S hS hWS hρ
    exact ⟨fun e h c => h (this.2 (by simp [e]) c), fun e h c => h (this.1 (by simp [e]) c)⟩
  | and φ ψ ih1 ih2 =>
    intro b hb ρ
    obtain ⟨W1, hW1, hl1, hw1⟩ := ih1 b hb.1 ρ
    obtain ⟨W2, hW2, hl2, hw2⟩ := ih2 b hb.2 ρ
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp [weight]; omega, fun S hS hWS hρ => ?_⟩
    rw [List.append_subset] at hWS
    have h1 := hw1 S hS hWS.1 hρ
    have h2 := hw2 S hS hWS.2 hρ
    exact ⟨fun e h => ⟨h1.1 e h.1, h2.1 e h.2⟩, fun e h => ⟨h1.2 e h.1, h2.2 e h.2⟩⟩
  | or φ ψ ih1 ih2 =>
    intro b hb ρ
    obtain ⟨W1, hW1, hl1, hw1⟩ := ih1 b hb.1 ρ
    obtain ⟨W2, hW2, hl2, hw2⟩ := ih2 b hb.2 ρ
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp [weight]; omega, fun S hS hWS hρ => ?_⟩
    rw [List.append_subset] at hWS
    have h1 := hw1 S hS hWS.1 hρ
    have h2 := hw2 S hS hWS.2 hρ
    exact ⟨fun e h => h.imp (h1.1 e) (h2.1 e), fun e h => h.imp (h1.2 e) (h2.2 e)⟩

theorem mixed {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) (hφ : Mixed 1 φ) :
    ∃ W ⊆ G.leaves, W.length ≤ weight φ ∧ ∀ S, S ⊆ G.leaves → W ⊆ S →
      (Claim.holds P (sub G S) Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  have he : ∀ S, In Env.empty S := fun S i a h => by cases h
  induction φ with
  | tt => exact ⟨[], List.nil_subset _, Nat.zero_le _, fun _ _ _ => Iff.rfl⟩
  | ff => exact ⟨[], List.nil_subset _, Nat.zero_le _, fun _ _ _ => Iff.rfl⟩
  | base e => exact e.elim
  | within i x => exact ⟨[], List.nil_subset _, Nat.zero_le _, fun S hS _ => within_iff hS (he S) i x⟩
  | same i j => exact ⟨[], List.nil_subset _, Nat.zero_le _, fun _ _ _ => Iff.rfl⟩
  | reach s t ℓ =>
    obtain ⟨W, hW, hl, h⟩ := reach_wit (P := P) hE Env.empty s t ℓ
    exact ⟨W, hW, hl, fun S _ hWS => ⟨reach_down, h S hWS⟩⟩
  | ex i x φ _ =>
    have hs : Sided 1 true (.ex i x φ) := ⟨rfl, hφ⟩
    obtain ⟨W, hW, hl, h⟩ := wit (P := P) hE _ true hs Env.empty
    exact ⟨W, hW, hl, fun S hS hWS => ⟨(up _ true hs S hS _ (he S)).1 rfl, (h S hS hWS (he S)).1 rfl⟩⟩
  | all i x φ _ =>
    have hs : Sided 1 false (.all i x φ) := ⟨rfl, hφ⟩
    obtain ⟨W, hW, hl, h⟩ := wit (P := P) hE _ false hs Env.empty
    exact ⟨W, hW, hl, fun S hS hWS => ⟨(h S hS hWS (he S)).2 rfl, (up _ false hs S hS _ (he S)).2 rfl⟩⟩
  | not φ ih =>
    obtain ⟨W, hW, hl, h⟩ := ih hφ
    exact ⟨W, hW, by simp [weight]; omega, fun S hS hWS => not_congr (h S hS hWS)⟩
  | and φ ψ ih1 ih2 =>
    obtain ⟨W1, hW1, hl1, h1⟩ := ih1 hφ.1
    obtain ⟨W2, hW2, hl2, h2⟩ := ih2 hφ.2
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp [weight]; omega, fun S hS hWS => ?_⟩
    rw [List.append_subset] at hWS
    exact and_congr (h1 S hS hWS.1) (h2 S hS hWS.2)
  | or φ ψ ih1 ih2 =>
    obtain ⟨W1, hW1, hl1, h1⟩ := ih1 hφ.1
    obtain ⟨W2, hW2, hl2, h2⟩ := ih2 hφ.2
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp [weight]; omega, fun S hS hWS => ?_⟩
    rw [List.append_subset] at hWS
    exact or_congr (h1 S hS hWS.1) (h2 S hS hWS.2)

theorem flat_len {α : Type} (l : List α) (f : α → List ℕ) (n : ℕ) (h : ∀ a ∈ l, (f a).length ≤ n) :
    (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem goal {P : Pres} {G : Comp} (hG : P.Completes G) {φ : Claim} (hφ : Mixed 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ weight φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  classical
  obtain ⟨W, hW, hl, h⟩ := mixed (P := P) hG.edges φ hφ
  let f : ℕ → List ℕ := fun x => if h : ∃ a, a ∈ G.leaves ∧ P.den G x a then [h.choose] else []
  let g : Edge → List ℕ := fun e => if h : ∃ d, d ∈ G.E ∧ P.den G e.1 d.1 ∧ P.den G e.2 d.2 then
    [h.choose.1, h.choose.2] else []
  let S := W ++ P.refs.flatMap f ++ P.known.flatMap g
  have hf : ∀ x, f x ⊆ G.leaves := by
    intro x a ha
    simp only [f] at ha
    split at ha
    · rename_i c
      rw [List.mem_singleton.1 ha]; exact c.choose_spec.1
    · cases ha
  have hg : ∀ e, g e ⊆ G.leaves := by
    intro e a ha
    simp only [g] at ha
    split at ha
    · rename_i c
      have := hG.edges _ c.choose_spec.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact this.1
      · exact this.2
    · cases ha
  have hS : S ⊆ G.leaves := by
    intro a ha
    simp only [S, List.mem_append, List.mem_flatMap] at ha
    rcases ha with (ha | ⟨x, _, ha⟩) | ⟨e, _, ha⟩
    · exact hW ha
    · exact hf x ha
    · exact hg e ha
  have hWS : W ⊆ S := fun a ha => by simp [S, ha]
  refine ⟨sub G S, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, h S hS hWS⟩
  · intro e he
    exact (mem_sub.1 he).2
  · intro a ha o ho
    exact hG.own a (hS ha) o ho
  · intro x hx hu
    have c : ∃ a, a ∈ G.leaves ∧ P.den G x a := hG.pres x hx hu
    refine ⟨c.choose, ?_, c.choose_spec.2⟩
    show c.choose ∈ S
    simp only [S, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨x, hx, by simp only [f, dif_pos c, List.mem_singleton]⟩)
  · intro e he
    exact hG.lic e (mem_sub.1 he).1
  · intro e he
    have c : ∃ d, d ∈ G.E ∧ P.den G e.1 d.1 ∧ P.den G e.2 d.2 := hG.kn e he
    have m : ∀ a ∈ [c.choose.1, c.choose.2], a ∈ S := by
      intro a ha
      simp only [S, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, he, by simpa only [g, dif_pos c] using ha⟩
    exact ⟨c.choose, mem_sub.2 ⟨c.choose_spec.1, m _ (by simp), m _ (by simp)⟩, c.choose_spec.2⟩
  · show S.length ≤ _
    have h1 := flat_len P.refs f 1 fun x _ => by simp only [f]; split <;> simp
    have h2 := flat_len P.known g 2 fun x _ => by simp only [g]; split <;> simp
    simp only [S, List.length_append]
    omega

end Task

#print axioms Task.goal
