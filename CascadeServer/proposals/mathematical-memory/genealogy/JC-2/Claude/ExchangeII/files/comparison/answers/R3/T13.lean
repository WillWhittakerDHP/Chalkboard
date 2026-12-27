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

/-- The part of `G` on the leaves `S`. -/
def part (G : Comp) (S : List ℕ) : Comp :=
  ⟨S, G.owner, G.E.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)⟩

theorem mem_part {G : Comp} {S : List ℕ} {e : Edge} : e ∈ (part G S).E ↔ e ∈ G.E ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [part]

theorem den_part {P : Pres} {G : Comp} {S : List ℕ} {x a : ℕ} : P.den (part G S) x a ↔ P.den G x a := Iff.rfl

theorem walk_mono {E E' : List Edge} (h : ∀ e ∈ E, e ∈ E') {k a b : ℕ} (w : Walk E k a b) : Walk E' k a b := by
  induction w with
  | nil a => exact .nil a
  | cons he _ ih => exact .cons (h _ he) ih

theorem walk_support {E : List Edge} {L : List ℕ} (hE : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) {k a b : ℕ}
    (w : Walk E k a b) (ha : a ∈ L) : ∃ S ⊆ L, S.length ≤ k + 1 ∧ a ∈ S ∧
      ∀ E' : List Edge, (∀ e ∈ E, e.1 ∈ S → e.2 ∈ S → e ∈ E') → Walk E' k a b := by
  induction w with
  | nil a => exact ⟨[a], by simpa using ha, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b he w ih =>
    obtain ⟨S, h1, h2, h3, h4⟩ := ih (hE _ he).2
    refine ⟨a :: S, List.cons_subset.2 ⟨ha, h1⟩, by simpa using h2, by simp, fun E' hE' => ?_⟩
    exact .cons (hE' _ he (by simp) (List.mem_cons_of_mem _ h3))
      (h4 E' fun e h h' h'' => hE' e h (List.mem_cons_of_mem _ h') (List.mem_cons_of_mem _ h''))

def EnvIn (ρ : Env) (S : List ℕ) : Prop := ∀ i a, ρ i = some a → a ∈ S

theorem EnvIn.update {ρ : Env} {S : List ℕ} (h : EnvIn ρ S) {i a : ℕ} (ha : a ∈ S) :
    EnvIn (Function.update ρ i (some a)) S := by
  intro j b hb
  by_cases hj : j = i
  · subst hj; simp at hb; exact hb ▸ ha
  · rw [Function.update_of_ne hj] at hb; exact h j b hb

theorem mem_end_part {P : Pres} {G : Comp} {S : List ℕ} {ρ : Env} {s : End} :
    s.mem P (part G S) some ρ = s.mem P G some ρ := by
  cases s <;> rfl

theorem reach_up {P : Pres} {G : Comp} {S : List ℕ} {ρ : Env} {s t : End} {ℓ : ℕ}
    (h : PF.holds P (part G S) some noBase ρ (.reach s t ℓ)) : PF.holds P G some noBase ρ (.reach s t ℓ) := by
  simp only [PF.holds, mem_end_part] at h ⊢
  obtain ⟨a, c, k, ha, hc, h1, h2, hw⟩ := h
  exact ⟨a, c, k, ha, hc, h1, h2, walk_mono (fun e he => (mem_part.1 he).1) hw⟩

theorem leafOf_part {P : Pres} {G : Comp} {S : List ℕ} (hS : S ⊆ G.leaves) {x a : ℕ} :
    leafOf P (part G S) some x a ↔ a ∈ S ∧ leafOf P G some x a :=
  ⟨fun h => ⟨h.1, hS h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- Existential claims go up from a part, universal ones go down to it. -/
theorem up_down {P : Pres} {G : Comp} {S : List ℕ} (hS : S ⊆ G.leaves) (φ : Claim) :
    ∀ (b : Bool) (ρ : Env), Sided 1 b φ → EnvIn ρ S →
      (b = true → PF.holds P (part G S) some noBase ρ φ → PF.holds P G some noBase ρ φ) ∧
      (b = false → PF.holds P G some noBase ρ φ → PF.holds P (part G S) some noBase ρ φ) := by
  induction φ with
  | tt => exact fun _ _ _ _ => ⟨fun _ => id, fun _ => id⟩
  | ff => exact fun _ _ _ _ => ⟨fun _ => id, fun _ => id⟩
  | base b => exact b.elim
  | reach s t ℓ =>
    intro b ρ h hρ
    refine ⟨fun _ => reach_up, ?_⟩
    rintro rfl hG
    cases s with
    | names xs => cases t <;> simp [Sided] at h
    | var i =>
      cases t with
      | names xs => simp [Sided] at h
      | var j =>
        simp only [Sided, Bool.false_eq_true, false_or] at h
        obtain ⟨a, c, k, ha, hc, h1, h2, hw⟩ := hG
        obtain rfl : k = 1 := by omega
        cases hw with
        | cons he hw =>
          cases hw
          exact ⟨a, c, 1, ha, hc, h1, h2, .cons (mem_part.2 ⟨he, hρ i a ha, hρ j c hc⟩) (.nil _)⟩
  | within i x =>
    intro b ρ _ hρ
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rintro ⟨a, ha, hl⟩; exact ⟨a, ha, ((leafOf_part hS).1 hl).2⟩
    · rintro ⟨a, ha, hl⟩; exact ⟨a, ha, (leafOf_part hS).2 ⟨hρ i a ha, hl⟩⟩
  | same i j => exact fun _ _ _ _ => ⟨fun _ => id, fun _ => id⟩
  | ex i x φ ih =>
    intro b ρ h hρ
    refine ⟨?_, fun hb => absurd (hb.symm.trans h.1) (by simp)⟩
    rintro rfl ⟨a, ha, hφ⟩
    have ha' := (leafOf_part hS).1 ha
    exact ⟨a, ha'.2, (ih true _ h.2 (hρ.update ha'.1)).1 rfl hφ⟩
  | all i x φ ih =>
    intro b ρ h hρ
    refine ⟨fun hb => absurd (hb.symm.trans h.1) (by simp), ?_⟩
    rintro rfl hφ a ha
    have ha' := (leafOf_part hS).1 ha
    exact (ih false _ h.2 (hρ.update ha'.1)).2 rfl (hφ a ha'.2)
  | not φ ih =>
    intro b ρ h hρ
    have := ih (!b) ρ h hρ
    exact ⟨fun hb hn hG => hn (this.2 (by simp [hb]) hG), fun hb hn hG => hn (this.1 (by simp [hb]) hG)⟩
  | and φ ψ ih1 ih2 =>
    intro b ρ h hρ
    have h1 := ih1 b ρ h.1 hρ
    have h2 := ih2 b ρ h.2 hρ
    exact ⟨fun hb => And.imp (h1.1 hb) (h2.1 hb), fun hb => And.imp (h1.2 hb) (h2.2 hb)⟩
  | or φ ψ ih1 ih2 =>
    intro b ρ h hρ
    have h1 := ih1 b ρ h.1 hρ
    have h2 := ih2 b ρ h.2 hρ
    exact ⟨fun hb => Or.imp (h1.1 hb) (h2.1 hb), fun hb => Or.imp (h1.2 hb) (h2.2 hb)⟩

/-- `S'` is a set of at most `n` leaves after which `p` holds of every larger part. -/
def From (G : Comp) (ρ : Env) (n : ℕ) (p : Comp → Prop) : Prop :=
  ∃ S' ⊆ G.leaves, S'.length ≤ n ∧ ∀ S ⊆ G.leaves, S' ⊆ S → EnvIn ρ S → p (part G S)

theorem From.imp {G : Comp} {ρ : Env} {n m : ℕ} {p q : Comp → Prop} (h : From G ρ n p) (hn : n ≤ m)
    (hpq : ∀ H, p H → q H) : From G ρ m q := by
  obtain ⟨S, h1, h2, h3⟩ := h
  exact ⟨S, h1, h2.trans hn, fun T hT hS hρ => hpq _ (h3 T hT hS hρ)⟩

theorem From.both {G : Comp} {ρ : Env} {n m k : ℕ} {p q : Comp → Prop} (h : From G ρ n p) (h' : From G ρ m q)
    (hk : n + m ≤ k) : From G ρ k fun H => p H ∧ q H := by
  obtain ⟨S, h1, h2, h3⟩ := h
  obtain ⟨S', h1', h2', h3'⟩ := h'
  refine ⟨S ++ S', List.append_subset.2 ⟨h1, h1'⟩, by simp only [List.length_append]; omega, fun T hT hS hρ => ?_⟩
  have := List.append_subset.1 hS
  exact ⟨h3 T hT this.1 hρ, h3' T hT this.2 hρ⟩

theorem From.wit {G : Comp} {ρ : Env} {n i a : ℕ} {p : Comp → Prop} (ha : a ∈ G.leaves)
    (h : From G (Function.update ρ i (some a)) n p) : From G ρ (n + 1) fun H => a ∈ H.leaves ∧ p H := by
  obtain ⟨S, h1, h2, h3⟩ := h
  refine ⟨a :: S, List.cons_subset.2 ⟨ha, h1⟩, by simpa using h2, fun T hT hS hρ => ?_⟩
  have := List.cons_subset.1 hS
  exact ⟨this.1, h3 T hT this.2 (hρ.update this.1)⟩

theorem witnesses {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) :
    ∀ (b : Bool) (ρ : Env), Sided 1 b φ → EnvIn ρ G.leaves →
      (b = true → PF.holds P G some noBase ρ φ → From G ρ (weight φ) fun H => PF.holds P H some noBase ρ φ) ∧
      (b = false → ¬ PF.holds P G some noBase ρ φ → From G ρ (weight φ) fun H => ¬ PF.holds P H some noBase ρ φ) := by
  have atom : ∀ (φ : Claim) (ρ : Env), Sided 1 true φ → ¬ PF.holds P G some noBase ρ φ →
      From G ρ (weight φ) fun H => ¬ PF.holds P H some noBase ρ φ := fun φ ρ h hn =>
    ⟨[], by simp, by simp, fun S hS _ hρ hH => hn ((up_down hS φ true ρ h hρ).1 rfl hH)⟩
  have atom' : ∀ (φ : Claim) (ρ : Env), Sided 1 false φ → PF.holds P G some noBase ρ φ →
      From G ρ (weight φ) fun H => PF.holds P H some noBase ρ φ := fun φ ρ h hn =>
    ⟨[], by simp, by simp, fun S hS _ hρ => (up_down hS φ false ρ h hρ).2 rfl hn⟩
  induction φ with
  | tt => exact fun b ρ _ _ => ⟨fun _ => atom' .tt ρ trivial, fun _ => atom .tt ρ trivial⟩
  | ff => exact fun b ρ _ _ => ⟨fun _ => atom' .ff ρ trivial, fun _ => atom .ff ρ trivial⟩
  | base b => exact b.elim
  | within i x => exact fun b ρ _ _ => ⟨fun _ => atom' (.within i x) ρ trivial, fun _ => atom (.within i x) ρ trivial⟩
  | same i j => exact fun b ρ _ _ => ⟨fun _ => atom' (.same i j) ρ trivial, fun _ => atom (.same i j) ρ trivial⟩
  | reach s t ℓ =>
    intro b ρ _ hρ
    refine ⟨fun _ => ?_, fun _ => atom (.reach s t ℓ) ρ (by cases s <;> cases t <;> simp [Sided])⟩
    rintro ⟨a, c, k, ha, hc, h1, h2, hw⟩
    have haL : a ∈ G.leaves := by
      cases hw with
      | nil => omega
      | cons he _ => exact (hE _ he).1
    obtain ⟨S', s1, s2, -, s4⟩ := walk_support hE hw haL
    refine ⟨S', s1, s2.trans (by simp only [weight]; omega), fun S hS hS' _ => ?_⟩
    simp only [PF.holds, mem_end_part]
    exact ⟨a, c, k, ha, hc, h1, h2, s4 _ fun e he h h' => mem_part.2 ⟨he, hS' h, hS' h'⟩⟩
  | ex i x φ ih =>
    intro b ρ h hρ
    refine ⟨?_, fun hb => absurd (hb.symm.trans h.1) (by simp)⟩
    rintro rfl ⟨a, ha, hφ⟩
    have h1 := ((ih true _ h.2 (hρ.update ha.1)).1 rfl hφ).wit ha.1
    obtain ⟨S', s1, s2, s3⟩ := h1
    exact ⟨S', s1, s2, fun S hS hS' hρ' => ⟨a, ⟨(s3 S hS hS' hρ').1, ha.2⟩, (s3 S hS hS' hρ').2⟩⟩
  | all i x φ ih =>
    intro b ρ h hρ
    refine ⟨fun hb => absurd (hb.symm.trans h.1) (by simp), ?_⟩
    rintro rfl hn
    simp only [PF.holds, not_forall] at hn
    obtain ⟨a, ha, hφ⟩ := hn
    obtain ⟨S', s1, s2, s3⟩ := ((ih false _ h.2 (hρ.update ha.1)).2 rfl hφ).wit ha.1
    exact ⟨S', s1, s2, fun S hS hS' hρ' hH => (s3 S hS hS' hρ').2 (hH a ⟨(s3 S hS hS' hρ').1, ha.2⟩)⟩
  | not φ ih =>
    intro b ρ h hρ
    have := ih (!b) ρ h hρ
    refine ⟨fun hb hn => (this.2 (by simp [hb]) hn).imp (Nat.le_succ _) fun _ => id, fun hb hn => ?_⟩
    exact (this.1 (by simp [hb]) (not_not.1 hn)).imp (Nat.le_succ _) fun _ hH hn => hn hH
  | and φ ψ ih1 ih2 =>
    intro b ρ h hρ
    have h1 := ih1 b ρ h.1 hρ
    have h2 := ih2 b ρ h.2 hρ
    refine ⟨fun hb hG => (h1.1 hb hG.1).both (h2.1 hb hG.2) (Nat.le_succ _), fun hb hn => ?_⟩
    by_cases hφ : PF.holds P G some noBase ρ φ
    · exact (h2.2 hb fun hψ => hn ⟨hφ, hψ⟩).imp (by simp only [weight]; omega) fun _ hH hH' => hH hH'.2
    · exact (h1.2 hb hφ).imp (by simp only [weight]; omega) fun _ hH hH' => hH hH'.1
  | or φ ψ ih1 ih2 =>
    intro b ρ h hρ
    have h1 := ih1 b ρ h.1 hρ
    have h2 := ih2 b ρ h.2 hρ
    refine ⟨fun hb hG => ?_, fun hb hn => ?_⟩
    · rcases hG with hG | hG
      · exact (h1.1 hb hG).imp (by simp only [weight]; omega) fun _ => Or.inl
      · exact (h2.1 hb hG).imp (by simp only [weight]; omega) fun _ => Or.inr
    · exact ((h1.2 hb fun h => hn (.inl h)).both (h2.2 hb fun h => hn (.inr h)) (Nat.le_succ _)).imp le_rfl
        fun _ hH hH' => hH'.elim hH.1 hH.2

theorem sided_iff {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) {φ : Claim} {b : Bool}
    (h : Sided 1 b φ) : From G Env.empty (weight φ) fun H =>
      (PF.holds P H some noBase Env.empty φ ↔ PF.holds P G some noBase Env.empty φ) := by
  have h0 : ∀ S, EnvIn Env.empty S := fun S i a h => by simp [Env.empty] at h
  have hw := witnesses (P := P) hE φ b Env.empty h (h0 _)
  by_cases hφ : PF.holds P G some noBase Env.empty φ
  · cases b with
    | true => exact (hw.1 rfl hφ).imp le_rfl fun _ hH => iff_of_true hH hφ
    | false => exact ⟨[], by simp, by simp, fun S hS _ _ => iff_of_true ((up_down hS φ false _ h (h0 _)).2 rfl hφ) hφ⟩
  · cases b with
    | false => exact (hw.2 rfl hφ).imp le_rfl fun _ hH => iff_of_false hH hφ
    | true => exact ⟨[], by simp, by simp, fun S hS _ _ =>
        iff_of_false (fun hH => hφ ((up_down hS φ true _ h (h0 _)).1 rfl hH)) hφ⟩

theorem mixed_iff {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim)
    (h : Mixed 1 φ) : From G Env.empty (weight φ) fun H =>
      (PF.holds P H some noBase Env.empty φ ↔ PF.holds P G some noBase Env.empty φ) := by
  induction φ with
  | tt => exact sided_iff hE (b := true) trivial
  | ff => exact sided_iff hE (b := true) trivial
  | base b => exact b.elim
  | within i x => exact sided_iff hE (b := true) trivial
  | same i j => exact sided_iff hE (b := true) trivial
  | reach s t ℓ => exact sided_iff hE (b := true) (by cases s <;> cases t <;> simp [Sided])
  | ex i x φ _ => exact sided_iff hE (b := true) ⟨rfl, h⟩
  | all i x φ _ => exact sided_iff hE (b := false) ⟨rfl, h⟩
  | not φ ih => exact (ih h).imp (Nat.le_succ _) fun _ => not_congr
  | and φ ψ ih1 ih2 => exact ((ih1 h.1).both (ih2 h.2) (Nat.le_succ _)).imp le_rfl fun _ h => and_congr h.1 h.2
  | or φ ψ ih1 ih2 => exact ((ih1 h.1).both (ih2 h.2) (Nat.le_succ _)).imp le_rfl fun _ h => or_congr h.1 h.2

theorem refs_wit {P : Pres} {G : Comp} (l : List ℕ) (h : ∀ x ∈ l, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a) :
    ∃ S ⊆ G.leaves, S.length ≤ l.length ∧ ∀ x ∈ l, x ∉ P.unsettled → ∃ a ∈ S, P.den G x a := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hx : x ∈ P.unsettled
    · refine ⟨S, h1, h2.trans (by simp), fun y hy hu => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hx hu
      · exact h3 y hy hu
    · obtain ⟨a, ha, had⟩ := h x (by simp) hx
      refine ⟨a :: S, List.cons_subset.2 ⟨ha, h1⟩, by simpa using h2, fun y hy hu => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, by simp, had⟩
      · obtain ⟨c, hc, hcd⟩ := h3 y hy hu
        exact ⟨c, List.mem_cons_of_mem _ hc, hcd⟩

theorem known_wit {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (l : List Edge)
    (h : ∀ e ∈ l, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2) :
    ∃ S ⊆ G.leaves, S.length ≤ 2 * l.length ∧
      ∀ e ∈ l, ∃ f ∈ G.E, (f.1 ∈ S ∧ f.2 ∈ S) ∧ P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨f, hf, hfd⟩ := h x (by simp)
    refine ⟨f.1 :: f.2 :: S, List.cons_subset.2 ⟨(hE f hf).1, List.cons_subset.2 ⟨(hE f hf).2, h1⟩⟩,
      by simp only [List.length_cons]; omega, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨f, hf, by simp, hfd⟩
    · obtain ⟨g, hg, hgS, hgd⟩ := h3 y hy
      exact ⟨g, hg, by simp [hgS], hgd⟩

theorem goal {P : Pres} {G : Comp} (hG : P.Completes G) {φ : Claim} (hφ : Mixed 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ weight φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  obtain ⟨S1, a1, b1, c1⟩ := mixed_iff (P := P) hG.edges φ hφ
  obtain ⟨S2, a2, b2, c2⟩ := refs_wit P.refs hG.pres
  obtain ⟨S3, a3, b3, c3⟩ := known_wit hG.edges P.known hG.kn
  have hS : S1 ++ S2 ++ S3 ⊆ G.leaves := List.append_subset.2 ⟨List.append_subset.2 ⟨a1, a2⟩, a3⟩
  refine ⟨part G (S1 ++ S2 ++ S3), ⟨fun e he => (mem_part.1 he).2, fun a ha => hG.own a (hS ha), fun x hx hu => ?_,
    fun e he => hG.lic e (mem_part.1 he).1, fun e he => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, ha, had⟩ := c2 x hx hu
    exact ⟨a, by simp [part, ha], had⟩
  · obtain ⟨f, hf, hfS, hfd⟩ := c3 e he
    exact ⟨f, mem_part.2 ⟨hf, by simp [hfS]⟩, hfd⟩
  · simp only [part, List.length_append]; omega
  · exact c1 _ hS (by intro a ha; simp [ha]) fun i a h => by simp [Env.empty] at h

end Task
