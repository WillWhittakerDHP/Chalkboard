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

theorem walk_set {E : List Edge} {k a b : ℕ} (w : Walk E k a b) : ∃ L : List ℕ, L.length ≤ k + 1 ∧ a ∈ L ∧ b ∈ L ∧
    ∀ E' : List Edge, (∀ e ∈ E, e.1 ∈ L → e.2 ∈ L → e ∈ E') → Walk E' k a b := by
  induction w with
  | nil a => exact ⟨[a], by simp, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b he w ih =>
    obtain ⟨S, hl, hm, hb, hw⟩ := ih
    refine ⟨a :: S, by simp; omega, List.mem_cons_self, List.mem_cons_of_mem _ hb, fun E' h => ?_⟩
    refine .cons (h _ he List.mem_cons_self (List.mem_cons_of_mem _ hm)) (hw E' fun e he h1 h2 => ?_)
    exact h e he (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)

open Classical in
noncomputable def cut (G : Comp) (S : ℕ → Prop) : Comp :=
  ⟨(G.leaves.filter (fun a => decide (S a))).dedup, G.owner,
    G.E.filter (fun e => decide (S e.1) && decide (S e.2))⟩

theorem mem_cut_leaves {G : Comp} {S : ℕ → Prop} {a : ℕ} : a ∈ (cut G S).leaves ↔ a ∈ G.leaves ∧ S a := by
  classical
  simp [cut]

theorem mem_cut_E {G : Comp} {S : ℕ → Prop} {e : Edge} : e ∈ (cut G S).E ↔ e ∈ G.E ∧ S e.1 ∧ S e.2 := by
  classical
  simp [cut]

def Good (ρ : Env) (S : ℕ → Prop) : Prop := ∀ i a, ρ i = some a → S a

theorem Good.update {ρ : Env} {S : ℕ → Prop} (h : Good ρ S) (i : ℕ) {a : ℕ} (ha : S a) :
    Good (Function.update ρ i (some a)) S := by
  intro j b hb
  by_cases e : j = i
  · subst e; rw [Function.update_self] at hb; cases hb; exact ha
  · rw [Function.update_of_ne e] at hb; exact h j b hb

theorem leafOf_cut {P : Pres} {G : Comp} {S : ℕ → Prop} {x a : ℕ} :
    leafOf P (cut G S) some x a ↔ leafOf P G some x a ∧ S a := by
  unfold leafOf
  rw [mem_cut_leaves]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem reach_down {P : Pres} {G : Comp} {S : ℕ → Prop} {ρ : Env} {s t : End} {ℓ : ℕ}
    (h : Claim.holds P (cut G S) ρ (.reach s t ℓ)) : Claim.holds P G ρ (.reach s t ℓ) :=
  RouteP.map (E' := G.E) id (fun e he => (mem_cut_E.1 he).1) (fun _ h => h) (fun _ h => h) h

theorem reach_wit {P : Pres} {G : Comp} {ρ : Env} {s t : End} {ℓ : ℕ}
    (h : Claim.holds P G ρ (.reach s t ℓ)) : ∃ W : List ℕ, W.length ≤ ℓ + 1 ∧
      ∀ S : ℕ → Prop, (∀ a ∈ W, S a) → Claim.holds P (cut G S) ρ (.reach s t ℓ) := by
  obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
  obtain ⟨L, hl, _, _, hw⟩ := walk_set w
  refine ⟨L, by omega, fun S hS => ⟨a, c, k, ha, hc, h1, h2, hw _ fun e he h1 h2 => ?_⟩⟩
  exact mem_cut_E.2 ⟨he, hS _ h1, hS _ h2⟩

theorem same_cut {P : Pres} {G : Comp} {S : ℕ → Prop} {ρ : Env} {i j : ℕ} :
    Claim.holds P (cut G S) ρ (.same i j) ↔ Claim.holds P G ρ (.same i j) := Iff.rfl

theorem within_cut {P : Pres} {G : Comp} {S : ℕ → Prop} {ρ : Env} (hρ : Good ρ S) {i x : ℕ} :
    Claim.holds P (cut G S) ρ (.within i x) ↔ Claim.holds P G ρ (.within i x) := by
  change (∃ a, ρ i = some a ∧ leafOf P (cut G S) some x a) ↔ ∃ a, ρ i = some a ∧ leafOf P G some x a
  constructor
  · rintro ⟨a, h, hl⟩; exact ⟨a, h, (leafOf_cut.1 hl).1⟩
  · rintro ⟨a, h, hl⟩; exact ⟨a, h, leafOf_cut.2 ⟨hl, hρ i a h⟩⟩

def Pres1 (P : Pres) (G : Comp) (b : Bool) (φ : Claim) (S : ℕ → Prop) (ρ : Env) : Prop :=
  match b with
  | true => Claim.holds P (cut G S) ρ φ → Claim.holds P G ρ φ
  | false => Claim.holds P G ρ φ → Claim.holds P (cut G S) ρ φ

def Pres2 (P : Pres) (G : Comp) (b : Bool) (φ : Claim) (S : ℕ → Prop) (ρ : Env) : Prop :=
  match b with
  | true => Claim.holds P G ρ φ → Claim.holds P (cut G S) ρ φ
  | false => Claim.holds P (cut G S) ρ φ → Claim.holds P G ρ φ

theorem sided {P : Pres} {G : Comp} : ∀ (φ : Claim) (b : Bool), Sided 1 b φ →
    (∀ S ρ, Good ρ S → Pres1 P G b φ S ρ) ∧
    (∀ ρ, ∃ W : List ℕ, W.length ≤ weight φ ∧ ∀ S : ℕ → Prop, (∀ a ∈ W, S a) → Good ρ S → Pres2 P G b φ S ρ) := by
  intro φ
  induction φ with
  | tt =>
    intro b _
    exact ⟨fun S ρ _ => by cases b <;> exact id, fun ρ => ⟨[], by simp, fun S _ _ => by cases b <;> exact id⟩⟩
  | ff =>
    intro b _
    exact ⟨fun S ρ _ => by cases b <;> exact id, fun ρ => ⟨[], by simp, fun S _ _ => by cases b <;> exact id⟩⟩
  | base e => exact e.elim
  | same i j =>
    intro b _
    exact ⟨fun S ρ _ => by cases b <;> exact id, fun ρ => ⟨[], by simp, fun S _ _ => by cases b <;> exact id⟩⟩
  | within i x =>
    intro b _
    refine ⟨fun S ρ h => ?_, fun ρ => ⟨[], by simp, fun S _ h => ?_⟩⟩
    · cases b
      · exact (within_cut h).2
      · exact (within_cut h).1
    · cases b
      · exact (within_cut h).1
      · exact (within_cut h).2
  | reach s t ℓ =>
    intro b hb
    cases b with
    | true =>
      refine ⟨fun S ρ _ => reach_down, fun ρ => ?_⟩
      by_cases h : Claim.holds P G ρ (.reach s t ℓ)
      · obtain ⟨W, hl, hW⟩ := reach_wit h
        exact ⟨W, hl, fun S hS _ _ => hW S hS⟩
      · exact ⟨[], by simp, fun S _ _ h' => absurd h' h⟩
    | false =>
      refine ⟨fun S ρ hρ => ?_, fun ρ => ⟨[], by simp, fun S _ _ => reach_down⟩⟩
      cases s with
      | names xs => simp [Sided] at hb
      | var i =>
        cases t with
        | names ys => simp [Sided] at hb
        | var j =>
          have hℓ : ℓ ≤ 1 := by simpa [Sided] using hb
          rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
          have hk : k = 1 := by omega
          subst hk
          cases w with
          | cons he w =>
            cases w with
            | nil =>
              refine ⟨a, c, 1, ha, hc, h1, h2, .cons (mem_cut_E.2 ⟨he, ?_, ?_⟩) (.nil _)⟩
              · exact hρ i a ha
              · exact hρ j c hc
  | ex i x φ ih =>
    intro b hb
    obtain ⟨rfl, hb⟩ : b = true ∧ Sided 1 b φ := by simpa [Sided] using hb
    obtain ⟨h1, h2⟩ := ih true hb
    refine ⟨fun S ρ hρ => ?_, fun ρ => ?_⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨ha, hS⟩ := leafOf_cut.1 ha
      exact ⟨a, ha, h1 S _ (hρ.update i hS) h⟩
    · by_cases h : Claim.holds P G ρ (.ex i x φ)
      · obtain ⟨a, ha, h⟩ := h
        obtain ⟨W, hl, hW⟩ := h2 (Function.update ρ i (some a))
        refine ⟨a :: W, by simp [weight]; omega, fun S hS hρ _ => ?_⟩
        have haS : S a := hS a List.mem_cons_self
        exact ⟨a, leafOf_cut.2 ⟨ha, haS⟩,
          hW S (fun c hc => hS c (List.mem_cons_of_mem _ hc)) (hρ.update i haS) h⟩
      · exact ⟨[], by simp, fun S _ _ h' => absurd h' h⟩
  | all i x φ ih =>
    intro b hb
    obtain ⟨rfl, hb⟩ : b = false ∧ Sided 1 b φ := by simpa [Sided] using hb
    obtain ⟨h1, h2⟩ := ih false hb
    refine ⟨fun S ρ hρ => ?_, fun ρ => ?_⟩
    · intro h a ha
      obtain ⟨ha, hS⟩ := leafOf_cut.1 ha
      exact h1 S _ (hρ.update i hS) (h a ha)
    · by_cases h : Claim.holds P G ρ (.all i x φ)
      · exact ⟨[], by simp, fun S _ _ _ => h⟩
      · obtain ⟨a, h⟩ := not_forall.1 h
        obtain ⟨ha, h⟩ := Classical.not_imp.1 h
        obtain ⟨W, hl, hW⟩ := h2 (Function.update ρ i (some a))
        refine ⟨a :: W, by simp [weight]; omega, fun S hS hρ h' => ?_⟩
        have haS : S a := hS a List.mem_cons_self
        exact absurd (hW S (fun c hc => hS c (List.mem_cons_of_mem _ hc)) (hρ.update i haS)
          (h' a (leafOf_cut.2 ⟨ha, haS⟩))) h
  | not φ ih =>
    intro b hb
    have hb' : Sided 1 (!b) φ := by simpa [Sided] using hb
    obtain ⟨h1, h2⟩ := ih (!b) hb'
    refine ⟨fun S ρ hρ => ?_, fun ρ => ?_⟩
    · cases b
      · exact fun h h' => h (h1 S ρ hρ h')
      · exact fun h h' => h (h1 S ρ hρ h')
    · obtain ⟨W, hl, hW⟩ := h2 ρ
      refine ⟨W, by simp [weight]; omega, fun S hS hρ => ?_⟩
      cases b
      · exact fun h h' => h (hW S hS hρ h')
      · exact fun h h' => h (hW S hS hρ h')
  | and φ ψ ih1 ih2 =>
    intro b hb
    obtain ⟨hb1, hb2⟩ : Sided 1 b φ ∧ Sided 1 b ψ := by simpa [Sided] using hb
    obtain ⟨a1, a2⟩ := ih1 b hb1
    obtain ⟨c1, c2⟩ := ih2 b hb2
    refine ⟨fun S ρ hρ => ?_, fun ρ => ?_⟩
    · have x := a1 S ρ hρ
      have y := c1 S ρ hρ
      cases b
      · exact fun h => ⟨x h.1, y h.2⟩
      · exact fun h => ⟨x h.1, y h.2⟩
    · obtain ⟨W1, l1, w1⟩ := a2 ρ
      obtain ⟨W2, l2, w2⟩ := c2 ρ
      refine ⟨W1 ++ W2, by simp [weight]; omega, fun S hS hρ => ?_⟩
      have x := w1 S (fun a h => hS a (List.mem_append_left _ h)) hρ
      have y := w2 S (fun a h => hS a (List.mem_append_right _ h)) hρ
      cases b
      · exact fun h => ⟨x h.1, y h.2⟩
      · exact fun h => ⟨x h.1, y h.2⟩
  | or φ ψ ih1 ih2 =>
    intro b hb
    obtain ⟨hb1, hb2⟩ : Sided 1 b φ ∧ Sided 1 b ψ := by simpa [Sided] using hb
    obtain ⟨a1, a2⟩ := ih1 b hb1
    obtain ⟨c1, c2⟩ := ih2 b hb2
    refine ⟨fun S ρ hρ => ?_, fun ρ => ?_⟩
    · have x := a1 S ρ hρ
      have y := c1 S ρ hρ
      cases b
      · exact fun h => h.imp x y
      · exact fun h => h.imp x y
    · obtain ⟨W1, l1, w1⟩ := a2 ρ
      obtain ⟨W2, l2, w2⟩ := c2 ρ
      refine ⟨W1 ++ W2, by simp [weight]; omega, fun S hS hρ => ?_⟩
      have x := w1 S (fun a h => hS a (List.mem_append_left _ h)) hρ
      have y := w2 S (fun a h => hS a (List.mem_append_right _ h)) hρ
      cases b
      · exact fun h => h.imp x y
      · exact fun h => h.imp x y

theorem mixed {P : Pres} {G : Comp} : ∀ (φ : Claim), Mixed 1 φ → ∀ ρ, ∃ W : List ℕ, W.length ≤ weight φ ∧
    ∀ S : ℕ → Prop, (∀ a ∈ W, S a) → Good ρ S → (Claim.holds P (cut G S) ρ φ ↔ Claim.holds P G ρ φ) := by
  intro φ
  induction φ with
  | tt => exact fun _ ρ => ⟨[], by simp, fun S _ _ => Iff.rfl⟩
  | ff => exact fun _ ρ => ⟨[], by simp, fun S _ _ => Iff.rfl⟩
  | base e => exact e.elim
  | same i j => exact fun _ ρ => ⟨[], by simp, fun S _ _ => same_cut⟩
  | within i x => exact fun _ ρ => ⟨[], by simp, fun S _ h => within_cut h⟩
  | reach s t ℓ =>
    intro _ ρ
    by_cases h : Claim.holds P G ρ (.reach s t ℓ)
    · obtain ⟨W, hl, hW⟩ := reach_wit h
      exact ⟨W, hl, fun S hS _ => ⟨fun _ => h, fun _ => hW S hS⟩⟩
    · exact ⟨[], by simp, fun S _ _ => ⟨reach_down, fun h' => absurd h' h⟩⟩
  | ex i x φ _ =>
    intro hm ρ
    obtain ⟨h1, h2⟩ := sided (P := P) (G := G) (.ex i x φ) true (by
      have : Sided 1 true φ := by simpa [Mixed] using hm
      simpa [Sided] using this)
    obtain ⟨W, hl, hW⟩ := h2 ρ
    exact ⟨W, hl, fun S hS hρ => ⟨h1 S ρ hρ, hW S hS hρ⟩⟩
  | all i x φ _ =>
    intro hm ρ
    obtain ⟨h1, h2⟩ := sided (P := P) (G := G) (.all i x φ) false (by
      have : Sided 1 false φ := by simpa [Mixed] using hm
      simpa [Sided] using this)
    obtain ⟨W, hl, hW⟩ := h2 ρ
    exact ⟨W, hl, fun S hS hρ => ⟨hW S hS hρ, h1 S ρ hρ⟩⟩
  | not φ ih =>
    intro hm ρ
    obtain ⟨W, hl, hW⟩ := ih (by simpa [Mixed] using hm) ρ
    exact ⟨W, by simp [weight]; omega, fun S hS hρ => not_congr (hW S hS hρ)⟩
  | and φ ψ ih1 ih2 =>
    intro hm ρ
    obtain ⟨m1, m2⟩ : Mixed 1 φ ∧ Mixed 1 ψ := by simpa [Mixed] using hm
    obtain ⟨W1, l1, w1⟩ := ih1 m1 ρ
    obtain ⟨W2, l2, w2⟩ := ih2 m2 ρ
    refine ⟨W1 ++ W2, by simp [weight]; omega, fun S hS hρ => ?_⟩
    exact and_congr (w1 S (fun a h => hS a (List.mem_append_left _ h)) hρ)
      (w2 S (fun a h => hS a (List.mem_append_right _ h)) hρ)
  | or φ ψ ih1 ih2 =>
    intro hm ρ
    obtain ⟨m1, m2⟩ : Mixed 1 φ ∧ Mixed 1 ψ := by simpa [Mixed] using hm
    obtain ⟨W1, l1, w1⟩ := ih1 m1 ρ
    obtain ⟨W2, l2, w2⟩ := ih2 m2 ρ
    refine ⟨W1 ++ W2, by simp [weight]; omega, fun S hS hρ => ?_⟩
    exact or_congr (w1 S (fun a h => hS a (List.mem_append_left _ h)) hρ)
      (w2 S (fun a h => hS a (List.mem_append_right _ h)) hρ)

theorem goal {P : Pres} {G : Comp} (hG : P.Completes G) {φ : Claim} (hφ : Mixed 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ weight φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  classical
  obtain ⟨W, hl, hW⟩ := mixed (P := P) (G := G) φ hφ Env.empty
  let R : List ℕ := P.refs.map (fun x => if h : ∃ a ∈ G.leaves, P.den G x a then h.choose else 0)
  let K : List ℕ := P.known.flatMap (fun e =>
    if h : ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 then [h.choose.1, h.choose.2] else [0, 0])
  let S : ℕ → Prop := fun a => a ∈ W ++ R ++ K
  have hK : K.length = 2 * P.known.length := by
    have : ∀ (L : List Edge) (f : Edge → List ℕ), (∀ e, (f e).length = 2) → (L.flatMap f).length = 2 * L.length := by
      intro L f hf
      induction L with
      | nil => simp
      | cons a L ih => simp [List.flatMap_cons, hf, ih]; omega
    exact this _ _ (fun e => by split <;> rfl)
  refine ⟨cut G S, ?_, ?_, hW S (fun a h => ?_) (fun i a h => by simp [Env.empty] at h)⟩
  · refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨he, h1, h2⟩ := mem_cut_E.1 he
      exact ⟨mem_cut_leaves.2 ⟨(hG.edges e he).1, h1⟩, mem_cut_leaves.2 ⟨(hG.edges e he).2, h2⟩⟩
    · exact hG.own a (mem_cut_leaves.1 ha).1 o ho
    · have h := hG.pres x hx hu
      refine ⟨h.choose, mem_cut_leaves.2 ⟨h.choose_spec.1, ?_⟩, h.choose_spec.2⟩
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, ?_⟩))
      rw [dif_pos h]
    · exact hG.lic e (mem_cut_E.1 he).1
    · have h := hG.kn e he
      have m : ∀ a ∈ [h.choose.1, h.choose.2], S a := by
        intro a ha
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, ?_⟩)
        rw [dif_pos h]; exact ha
      exact ⟨h.choose, mem_cut_E.2 ⟨h.choose_spec.1, m _ (by simp), m _ (by simp)⟩, h.choose_spec.2⟩
  · have hsub : (cut G S).leaves ⊆ W ++ R ++ K := fun a ha => (mem_cut_leaves.1 ha).2
    have hn : (cut G S).leaves.Nodup := by
      unfold cut; exact List.nodup_dedup _
    have := (List.subperm_of_subset hn hsub).length_le
    have hR : R.length = P.refs.length := List.length_map ..
    simp only [List.length_append] at this
    omega
  · exact List.mem_append_left _ (List.mem_append_left _ h)

end Task
