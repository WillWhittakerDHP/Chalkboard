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

def cut (G : Comp) (S : List ℕ) : Comp :=
  ⟨S, G.owner, G.E.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)⟩

theorem mem_cut {G : Comp} {S : List ℕ} {e : Edge} : e ∈ (cut G S).E ↔ e ∈ G.E ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [cut, List.mem_filter]

def Inn (S : List ℕ) (ρ : Env) : Prop := ∀ i a, ρ i = some a → a ∈ S

theorem Inn.update {S : List ℕ} {ρ : Env} (h : Inn S ρ) {a : ℕ} (ha : a ∈ S) (i : ℕ) :
    Inn S (Function.update ρ i (some a)) := by
  intro j b hj
  by_cases hji : j = i
  · subst hji; simp at hj; exact hj ▸ ha
  · rw [Function.update_of_ne hji] at hj; exact h j b hj

theorem walk_up {G : Comp} {S : List ℕ} {k a b : ℕ} (w : Walk (cut G S).E k a b) : Walk G.E k a b :=
  w.mono fun _ he => (mem_cut.1 he).1

theorem walk_wit {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) {k a b : ℕ}
    (w : Walk G.E k a b) (ha : a ∈ G.leaves) : ∃ V : List ℕ, V ⊆ G.leaves ∧ V.length ≤ k + 1 ∧ a ∈ V ∧
      ∀ S : List ℕ, V ⊆ S → Walk (cut G S).E k a b := by
  induction w with
  | nil a => exact ⟨[a], by simpa using ha, by simp, by simp, fun _ _ => .nil a⟩
  | @cons k a m b he w ih =>
    obtain ⟨V, hV, hl, hm, hw⟩ := ih (hE _ he).2
    refine ⟨a :: V, List.cons_subset.2 ⟨ha, hV⟩, by simpa using hl, by simp, fun S h => ?_⟩
    rw [List.cons_subset] at h
    exact .cons (mem_cut.2 ⟨he, h.1, h.2 hm⟩) (hw S h.2)

theorem mem_end (P : Pres) (G : Comp) (S : List ℕ) (ρ : Env) (s : End) (a : ℕ) :
    End.mem P (cut G S) some ρ s a ↔ End.mem P G some ρ s a := by
  cases s <;> rfl

theorem route_up {P : Pres} {G : Comp} {S : List ℕ} {ρ : Env} {s t : End} {ℓ : ℕ}
    (h : Claim.holds P (cut G S) ρ (.reach s t ℓ)) : Claim.holds P G ρ (.reach s t ℓ) := by
  obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
  exact ⟨a, c, k, (mem_end ..).1 ha, (mem_end ..).1 hc, h1, h2, walk_up w⟩

theorem route_wit {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (ρ : Env)
    (s t : End) (ℓ : ℕ) : ∃ W : List ℕ, W ⊆ G.leaves ∧ W.length ≤ ℓ + 1 ∧ ∀ S : List ℕ, W ⊆ S →
      Claim.holds P G ρ (.reach s t ℓ) → Claim.holds P (cut G S) ρ (.reach s t ℓ) := by
  by_cases h : Claim.holds P G ρ (.reach s t ℓ)
  · obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
    have hal : a ∈ G.leaves := by
      cases w with
      | nil => omega
      | cons he _ => exact (hE _ he).1
    obtain ⟨V, hV, hl, -, hw⟩ := walk_wit hE w hal
    exact ⟨V, hV, by omega, fun S hS _ => ⟨a, c, k, (mem_end ..).2 ha, (mem_end ..).2 hc, h1, h2, hw S hS⟩⟩
  · exact ⟨[], by simp, by simp, fun _ _ h' => absurd h' h⟩

theorem sided_pres {P : Pres} {G : Comp} {S : List ℕ} (hS : S ⊆ G.leaves) (φ : Claim) :
    ∀ (b : Bool) (ρ : Env), Sided 1 b φ → Inn S ρ →
      (b = true → Claim.holds P (cut G S) ρ φ → Claim.holds P G ρ φ) ∧
      (b = false → Claim.holds P G ρ φ → Claim.holds P (cut G S) ρ φ) := by
  induction φ with
  | tt => exact fun _ _ _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | ff => exact fun _ _ _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | base e => exact e.elim
  | reach s t ℓ =>
    intro b ρ hs hρ
    refine ⟨fun _ h => route_up h, fun hb h => ?_⟩
    subst hb
    cases s with
    | names xs => cases t <;> exact absurd hs (by simp [Sided])
    | var i =>
      cases t with
      | names ys => exact absurd hs (by simp [Sided])
      | var j =>
        have hl : ℓ ≤ 1 := by simpa [Sided] using hs
        obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h
        refine ⟨a, c, k, (mem_end ..).2 ha, (mem_end ..).2 hc, h1, h2, ?_⟩
        have haS : a ∈ S := hρ i a ha
        have hcS : c ∈ S := hρ j c hc
        obtain rfl : k = 1 := by omega
        cases w with
        | cons he w' =>
          cases w'
          exact .cons (mem_cut.2 ⟨he, haS, hcS⟩) (.nil _)
  | within i x =>
    intro b ρ _ hρ
    refine ⟨fun _ ⟨a, ha, _, y, hy, hd⟩ => ⟨a, ha, hS (hρ i a ha), y, hy, hd⟩,
      fun _ ⟨a, ha, _, y, hy, hd⟩ => ⟨a, ha, hρ i a ha, y, hy, hd⟩⟩
  | same i j => exact fun _ _ _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | ex i x φ ih =>
    intro b ρ hs hρ
    obtain ⟨hb, hs⟩ := hs
    refine ⟨fun _ ⟨a, ⟨ha, hd⟩, h⟩ => ⟨a, ⟨hS ha, hd⟩, (ih b _ hs (hρ.update ha i)).1 hb h⟩,
      fun hb' => absurd (hb.symm.trans hb') (by simp)⟩
  | all i x φ ih =>
    intro b ρ hs hρ
    obtain ⟨hb, hs⟩ := hs
    exact ⟨fun hb' => absurd (hb.symm.trans hb') (by simp), fun _ h a ⟨ha, hd⟩ =>
      (ih b _ hs (hρ.update ha i)).2 hb (h a ⟨hS ha, hd⟩)⟩
  | not φ ih =>
    intro b ρ hs hρ
    have := ih (!b) ρ (by simpa [Sided] using hs) hρ
    exact ⟨fun hb h h' => h (this.2 (by simp [hb]) h'), fun hb h h' => h (this.1 (by simp [hb]) h')⟩
  | and φ ψ ih1 ih2 =>
    intro b ρ hs hρ
    have h1 := ih1 b ρ hs.1 hρ
    have h2 := ih2 b ρ hs.2 hρ
    exact ⟨fun hb h => ⟨h1.1 hb h.1, h2.1 hb h.2⟩, fun hb h => ⟨h1.2 hb h.1, h2.2 hb h.2⟩⟩
  | or φ ψ ih1 ih2 =>
    intro b ρ hs hρ
    have h1 := ih1 b ρ hs.1 hρ
    have h2 := ih2 b ρ hs.2 hρ
    exact ⟨fun hb h => h.imp (h1.1 hb) (h2.1 hb), fun hb h => h.imp (h1.2 hb) (h2.2 hb)⟩

theorem sided_wit {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) :
    ∀ (b : Bool) (ρ : Env), Sided 1 b φ → ∃ W : List ℕ, W ⊆ G.leaves ∧ W.length ≤ weight φ ∧
      ∀ S : List ℕ, W ⊆ S → S ⊆ G.leaves → Inn S ρ →
        (b = true → Claim.holds P G ρ φ → Claim.holds P (cut G S) ρ φ) ∧
        (b = false → Claim.holds P (cut G S) ρ φ → Claim.holds P G ρ φ) := by
  induction φ with
  | tt => exact fun _ _ _ => ⟨[], by simp, by simp, fun _ _ _ _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | ff => exact fun _ _ _ => ⟨[], by simp, by simp, fun _ _ _ _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | base e => exact e.elim
  | reach s t ℓ =>
    intro b ρ _
    obtain ⟨W, hW, hl, h⟩ := route_wit (P := P) hE ρ s t ℓ
    exact ⟨W, hW, by simpa [weight] using hl, fun S hS _ _ => ⟨fun _ => h S hS, fun _ => route_up⟩⟩
  | within i x =>
    intro b ρ _
    refine ⟨[], by simp, by simp, fun S _ hS hρ => ⟨fun _ ⟨a, ha, _, y, hy, hd⟩ => ⟨a, ha, hρ i a ha, y, hy, hd⟩,
      fun _ ⟨a, ha, _, y, hy, hd⟩ => ⟨a, ha, hS (hρ i a ha), y, hy, hd⟩⟩⟩
  | same i j => exact fun _ _ _ => ⟨[], by simp, by simp, fun _ _ _ _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | ex i x φ ih =>
    intro b ρ hs
    obtain ⟨rfl, hs⟩ := hs
    by_cases h : Claim.holds P G ρ (.ex i x φ)
    · obtain ⟨a, ⟨ha, hd⟩, h'⟩ := h
      obtain ⟨W, hW, hl, hw⟩ := ih true _ hs
      refine ⟨a :: W, List.cons_subset.2 ⟨ha, hW⟩, by simpa [weight] using hl, fun S hS hSG hρ => ?_⟩
      rw [List.cons_subset] at hS
      exact ⟨fun _ _ => ⟨a, ⟨hS.1, hd⟩, (hw S hS.2 hSG (hρ.update hS.1 i)).1 rfl h'⟩,
        fun hb => absurd hb (by simp)⟩
    · exact ⟨[], by simp, by simp, fun _ _ _ _ => ⟨fun _ h' => absurd h' h, fun hb => absurd hb (by simp)⟩⟩
  | all i x φ ih =>
    intro b ρ hs
    obtain ⟨rfl, hs⟩ := hs
    by_cases h : Claim.holds P G ρ (.all i x φ)
    · exact ⟨[], by simp, by simp, fun _ _ _ _ => ⟨fun hb => absurd hb (by simp), fun _ _ => h⟩⟩
    · have : ∃ a, leafOf P G some x a ∧ ¬ Claim.holds P G (Function.update ρ i (some a)) φ := by
        by_contra hc
        exact h fun a ha => by_contra fun hn => hc ⟨a, ha, hn⟩
      obtain ⟨a, ⟨ha, hd⟩, h'⟩ := this
      obtain ⟨W, hW, hl, hw⟩ := ih false _ hs
      refine ⟨a :: W, List.cons_subset.2 ⟨ha, hW⟩, by simpa [weight] using hl, fun S hS hSG hρ => ?_⟩
      rw [List.cons_subset] at hS
      exact ⟨fun hb => absurd hb (by simp), fun _ hc =>
        absurd ((hw S hS.2 hSG (hρ.update hS.1 i)).2 rfl (hc a ⟨hS.1, hd⟩)) h'⟩
  | not φ ih =>
    intro b ρ hs
    obtain ⟨W, hW, hl, hw⟩ := ih (!b) ρ (by simpa [Sided] using hs)
    refine ⟨W, hW, by simp only [weight]; omega, fun S hS hSG hρ => ?_⟩
    have := hw S hS hSG hρ
    exact ⟨fun hb h h' => h (this.2 (by simp [hb]) h'), fun hb h h' => h (this.1 (by simp [hb]) h')⟩
  | and φ ψ ih1 ih2 =>
    intro b ρ hs
    obtain ⟨W1, hW1, hl1, h1⟩ := ih1 b ρ hs.1
    obtain ⟨W2, hW2, hl2, h2⟩ := ih2 b ρ hs.2
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp only [weight, List.length_append]; omega,
      fun S hS hSG hρ => ?_⟩
    rw [List.append_subset] at hS
    have h1 := h1 S hS.1 hSG hρ
    have h2 := h2 S hS.2 hSG hρ
    exact ⟨fun hb h => ⟨h1.1 hb h.1, h2.1 hb h.2⟩, fun hb h => ⟨h1.2 hb h.1, h2.2 hb h.2⟩⟩
  | or φ ψ ih1 ih2 =>
    intro b ρ hs
    obtain ⟨W1, hW1, hl1, h1⟩ := ih1 b ρ hs.1
    obtain ⟨W2, hW2, hl2, h2⟩ := ih2 b ρ hs.2
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp only [weight, List.length_append]; omega,
      fun S hS hSG hρ => ?_⟩
    rw [List.append_subset] at hS
    have h1 := h1 S hS.1 hSG hρ
    have h2 := h2 S hS.2 hSG hρ
    exact ⟨fun hb h => h.imp (h1.1 hb) (h2.1 hb), fun hb h => h.imp (h1.2 hb) (h2.2 hb)⟩

theorem inn_empty (S : List ℕ) : Inn S Env.empty := fun _ _ h => by simp [Env.empty] at h

theorem mixed_wit {P : Pres} {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (φ : Claim) :
    Mixed 1 φ → ∃ W : List ℕ, W ⊆ G.leaves ∧ W.length ≤ weight φ ∧
      ∀ S : List ℕ, W ⊆ S → S ⊆ G.leaves →
        (Claim.holds P (cut G S) Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  induction φ with
  | tt => exact fun _ => ⟨[], by simp, by simp, fun _ _ _ => Iff.rfl⟩
  | ff => exact fun _ => ⟨[], by simp, by simp, fun _ _ _ => Iff.rfl⟩
  | base e => exact e.elim
  | reach s t ℓ =>
    intro _
    obtain ⟨W, hW, hl, h⟩ := route_wit (P := P) hE Env.empty s t ℓ
    exact ⟨W, hW, by simpa [weight] using hl, fun S hS _ => ⟨route_up, h S hS⟩⟩
  | within i x =>
    intro _
    refine ⟨[], by simp, by simp, fun S _ _ => ⟨?_, ?_⟩⟩ <;>
    · rintro ⟨a, ha, -⟩; simp [Env.empty] at ha
  | same i j => exact fun _ => ⟨[], by simp, by simp, fun _ _ _ => Iff.rfl⟩
  | ex i x φ _ =>
    intro h
    have hs : Sided 1 true (.ex i x φ) := ⟨rfl, h⟩
    obtain ⟨W, hW, hl, hw⟩ := sided_wit (P := P) hE (.ex i x φ) true Env.empty hs
    exact ⟨W, hW, hl, fun S hS hSG => ⟨(sided_pres hSG _ true _ hs (inn_empty S)).1 rfl,
      (hw S hS hSG (inn_empty S)).1 rfl⟩⟩
  | all i x φ _ =>
    intro h
    have hs : Sided 1 false (.all i x φ) := ⟨rfl, h⟩
    obtain ⟨W, hW, hl, hw⟩ := sided_wit (P := P) hE (.all i x φ) false Env.empty hs
    exact ⟨W, hW, hl, fun S hS hSG => ⟨(hw S hS hSG (inn_empty S)).2 rfl,
      (sided_pres hSG _ false _ hs (inn_empty S)).2 rfl⟩⟩
  | not φ ih =>
    intro h
    obtain ⟨W, hW, hl, hw⟩ := ih h
    exact ⟨W, hW, by simp only [weight]; omega, fun S hS hSG => not_congr (hw S hS hSG)⟩
  | and φ ψ ih1 ih2 =>
    intro h
    obtain ⟨W1, hW1, hl1, h1⟩ := ih1 h.1
    obtain ⟨W2, hW2, hl2, h2⟩ := ih2 h.2
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp only [weight, List.length_append]; omega,
      fun S hS hSG => ?_⟩
    rw [List.append_subset] at hS
    exact and_congr (h1 S hS.1 hSG) (h2 S hS.2 hSG)
  | or φ ψ ih1 ih2 =>
    intro h
    obtain ⟨W1, hW1, hl1, h1⟩ := ih1 h.1
    obtain ⟨W2, hW2, hl2, h2⟩ := ih2 h.2
    refine ⟨W1 ++ W2, List.append_subset.2 ⟨hW1, hW2⟩, by simp only [weight, List.length_append]; omega,
      fun S hS hSG => ?_⟩
    rw [List.append_subset] at hS
    exact or_congr (h1 S hS.1 hSG) (h2 S hS.2 hSG)

theorem pick {α : Type} (G : List ℕ) (l : List α) (k : ℕ) (Q : α → List ℕ → Prop)
    (hm : ∀ a V S, V ⊆ S → Q a V → Q a S)
    (h : ∀ a ∈ l, ∃ V : List ℕ, V ⊆ G ∧ V.length ≤ k ∧ Q a V) :
    ∃ W : List ℕ, W ⊆ G ∧ W.length ≤ k * l.length ∧ ∀ a ∈ l, Q a W := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨V, hV, hl, hQ⟩ := h a (by simp)
    obtain ⟨W, hW, hl', hQ'⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨V ++ W, List.append_subset.2 ⟨hV, hW⟩, by simp [Nat.mul_add]; omega, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hm _ _ _ (List.subset_append_left _ _) hQ
    · exact hm _ _ _ (List.subset_append_right _ _) (hQ' b hb)

theorem goal {P : Pres} {G : Comp} (hG : P.Completes G) {φ : Claim} (hφ : Mixed 1 φ) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ weight φ + P.refs.length + 2 * P.known.length ∧
      (Claim.holds P G' Env.empty φ ↔ Claim.holds P G Env.empty φ) := by
  obtain ⟨W, hW, hl, hw⟩ := mixed_wit (P := P) hG.edges φ hφ
  obtain ⟨R, hR, hlR, hpR⟩ := pick G.leaves (P.refs.filter fun x => decide (x ∉ P.unsettled)) 1
    (fun x V => ∃ a ∈ V, P.den G x a) (fun _ _ _ h ⟨a, ha, hd⟩ => ⟨a, h ha, hd⟩) (by
      intro x hx
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      obtain ⟨a, ha, hd⟩ := hG.pres x hx.1 hx.2
      exact ⟨[a], by simpa using ha, by simp, a, by simp, hd⟩)
  obtain ⟨K, hK, hlK, hpK⟩ := pick G.leaves P.known 2
    (fun e V => ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 ∧ f.1 ∈ V ∧ f.2 ∈ V)
    (fun _ _ _ h ⟨f, hf, h1, h2, h3, h4⟩ => ⟨f, hf, h1, h2, h h3, h h4⟩) (by
      intro e he
      obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
      obtain ⟨l1, l2⟩ := hG.edges f hf
      exact ⟨[f.1, f.2], by simp [l1, l2], by simp, f, hf, h1, h2, by simp, by simp⟩)
  have hSG : W ++ R ++ K ⊆ G.leaves := List.append_subset.2 ⟨List.append_subset.2 ⟨hW, hR⟩, hK⟩
  refine ⟨cut G (W ++ R ++ K), ?_, ?_, hw _ (fun a ha => by simp [ha]) hSG⟩
  · refine ⟨fun e he => (mem_cut.1 he).2, fun a ha o ho => hG.own a (hSG ha) o ho, fun x hx hu => ?_,
      fun e he => hG.lic e (mem_cut.1 he).1, fun e he => ?_⟩
    · obtain ⟨a, ha, hd⟩ := hpR x (List.mem_filter.2 ⟨hx, by simpa using hu⟩)
      exact ⟨a, show a ∈ W ++ R ++ K by simp [ha], hd⟩
    · obtain ⟨f, hf, h1, h2, h3, h4⟩ := hpK e he
      exact ⟨f, mem_cut.2 ⟨hf, by simp [h3], by simp [h4]⟩, h1, h2⟩
  · have := List.length_filter_le (fun x => decide (x ∉ P.unsettled)) P.refs
    change (W ++ R ++ K).length ≤ _
    simp only [List.length_append]
    omega

end Task
#print axioms Task.goal
