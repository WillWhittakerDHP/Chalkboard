import B2Group
set_option autoImplicit false

/-! # Consequences, and small examples for capabilities the sample does not touch -/
namespace Rival

/-! ## Three consequences -/

/-- Operations that never increase distance, with reports. -/
theorem gather {X E Y : Type*} [PseudoMetricSpace X] [Finite X] (f : E → X → X) (r : E → X → Y)
    (hf : ∀ e x y, dist (f e x) (f e y) ≤ dist x y) (ε : ℝ) :
    let M : Sys X E Y := ⟨r, f⟩
    (∀ x y, ∃ w, M.out w x = M.out w y → dist (M.go w x) (M.go w y) ≤ ε) →
      ∃ w : List E, w.length ≤ Nat.card X ^ 4 ∧ ∀ x y, M.out w x = M.out w y → dist (M.go w x) (M.go w y) ≤ ε := by
  intro M h
  obtain ⟨w, hl, hw⟩ := Sys.list_of_pairs (M := M) (D := fun x y => ε < dist x y) Set.finite_univ (fun _ _ _ => trivial)
    (fun e x y k => not_lt.2 ((hf e x y).trans (not_lt.1 k))) fun x _ y _ => (h x y).imp fun _ k o => not_lt.2 (k o)
  exact ⟨w, by rw [Set.ncard_univ] at hl; exact hl.trans_eq (by ring), fun x y o => not_lt.1 (hw x trivial y trivial o)⟩

/-- Labels shared by a group are never lost, and `k` points at a time witness a clash: then `k` points at a time suffice. -/
theorem gather_labels {X E Y A : Type*} [Finite X] (f : E → X → X) (r : E → X → Y) (R : X → A → Prop) (k : ℕ∞)
    (hf : ∀ e, ∀ K : Set X, (∃ a, ∀ x ∈ K, R x a) → ∃ a, ∀ x ∈ K, R (f e x) a)
    (hk : ∀ K : Set X, (∀ L ⊆ K, L.encard ≤ k → ∃ a, ∀ x ∈ L, R x a) → ∃ a, ∀ x ∈ K, R x a) :
    let M : Sys X E Y := ⟨r, f⟩
    let Good (w : List E) (K : Set X) : Prop :=
      ∀ L ⊆ K, (∀ x ∈ L, ∀ y ∈ L, M.out w x = M.out w y) → ∃ a, ∀ x ∈ L, R (M.go w x) a
    (∃ w, Good w Set.univ) ↔ ∀ K : Set X, K.encard ≤ k → ∃ w, Good w K := by
  intro M Good
  have keep : ∀ (v : List E) (g : X → X) (L : Set X), (∃ a, ∀ x ∈ L, R (g x) a) → ∃ a, ∀ x ∈ L, R (M.go v (g x)) a := by
    intro v; induction v with
    | nil => exact fun _ _ h => h
    | cons e v ih =>
      rintro g L ⟨a, h⟩
      refine ih (fun x => f e (g x)) L ?_
      obtain ⟨b, hb⟩ := hf e (g '' L) ⟨a, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
      exact ⟨b, fun x hx => hb _ ⟨x, hx, rfl⟩⟩
  refine ⟨fun ⟨w, h⟩ K _ => ⟨w, fun L _ => h L (Set.subset_univ _)⟩, fun h => ?_⟩
  have key : ∀ C : List (Set X), (∀ K ∈ C, K.encard ≤ k) → ∃ w, ∀ K ∈ C, Good w K := by
    intro C; induction C with
    | nil => exact fun _ => ⟨[], by simp⟩
    | cons K C ih =>
      intro hC
      obtain ⟨w, hw⟩ := ih fun K hK => hC K (List.mem_cons_of_mem _ hK)
      obtain ⟨v, hv⟩ := h (M.go w '' K) ((Set.encard_image_le _ _).trans (hC K (by simp)))
      refine ⟨w ++ v, fun K' hK' L hL o => ?_⟩
      simp only [Sys.out_append_eq] at o
      simp only [Sys.go_append]
      rcases List.mem_cons.1 hK' with rfl | hK'
      · obtain ⟨a, ha⟩ := hv (M.go w '' L) (Set.image_mono hL)
          (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (o x hx y hy).2)
        exact ⟨a, fun x hx => ha _ ⟨x, hx, rfl⟩⟩
      · exact keep v _ L (hw K' hK' L hL fun x hx y hy => (o x hx y hy).1)
  have hfin : {K : Set X | K.encard ≤ k}.Finite := Set.toFinite _
  obtain ⟨w, hw⟩ := key hfin.toFinset.toList (by simp)
  refine ⟨w, fun L _ o => ?_⟩
  obtain ⟨a, ha⟩ := hk (M.go w '' L) fun L' hL' hc => by
    choose! g hg using hL'
    obtain ⟨a, ha⟩ := hw (g '' L') (by simpa using (Set.encard_image_le _ _).trans hc) (g '' L') le_rfl (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact o _ (hg hx).1 _ (hg hy).1)
    exact ⟨a, fun x hx => by have := ha _ ⟨x, hx, rfl⟩; rwa [(hg hx).2] at this⟩
  exact ⟨a, fun x hx => ha _ ⟨x, hx, rfl⟩⟩

section
variable {X ι O A P : Type*} {t : ι → X → O}

/-- (Not new: the corpus has a form of this.)  Always an acceptable answer or a list of at most `k` that contains the truth. -/
theorem short_list (R : X → A → Prop) (J : Finset ι) (k : ℕ∞) (Γ : Set X) :
    (∃ (n : ℕ) (σ : Plan ι O (A ⊕ Set X)), Allowed (always ↑J) stay () σ n ∧
      Right (fun x => Sum.elim (R x) fun C : Set X => x ∈ C ∧ C.encard ≤ k) t σ Γ) ↔
    ∀ K ⊆ Γ, K.Nonempty → Blind t ↑J K → (∃ a, ∀ x ∈ K, R x a) ∨ K.encard ≤ k := by
  simp only [right_iff_can, answers_orList]
  rw [unbounded_iff (D := above k (answers R)) fun h => absurd (by simp) h.2]
  refine forall₄_congr fun K _ _ _ => ?_
  simp only [above, answers, Set.mem_ofPred_eq, not_and_or, not_not]

/-- What survives the loss of any `m` grounds. -/
theorem survives [Nonempty A] (R : X → A → Prop) (J : Finset ι) (base : Set X) (prem : P → X → Prop) (G : Set P) (m : ℕ) :
    (∀ L ⊆ G, L.encard ≤ m → ∃ (n : ℕ) (σ : Plan ι O A), Allowed (always ↑J) stay () σ n ∧
      Right R t σ (held base prem (G \ L))) ↔
    ∀ K ⊆ base, K.Nonempty → Blind t ↑J K → (¬ ∃ a, ∀ x ∈ K, R x a) →
      (m : ℕ∞) < {p | p ∈ G ∧ ∃ x ∈ K, ¬ prem p x}.encard := by
  have h0 : ∅ ∉ answers R := fun h => h ⟨Classical.arbitrary A, by simp⟩
  simp only [right_iff_can, unbounded_iff h0]
  constructor
  · intro h K hK hne hb d
    by_contra hm
    refine h {p | p ∈ G ∧ ∃ x ∈ K, ¬ prem p x} (fun p hp => hp.1) (not_lt.1 hm) K ((subset_held hK).2 ?_) hne hb d
    rintro ⟨x, hx, p, ⟨hp, hn⟩, n⟩; exact hn ⟨hp, x, hx, n⟩
  · intro h L _ hm K hK hne hb d
    have hB : K ⊆ base := hK.trans fun _ h => h.1
    refine absurd (h K hB hne hb d) (not_lt.2 ((Set.encard_le_encard ?_).trans hm))
    rintro p ⟨hp, x, hx, n⟩
    by_contra hL; exact n ((hK hx).2 p ⟨hp, hL⟩)
end

/-! ## Examples -/

/-- One report against two of the same fact: the same verdict now, different after the same loss (`false` withdrawn). -/
theorem one_or_two_reports : let prem : Bool → Bool → Prop := fun _ x => x = true
    Quiet (held Set.univ prem {false}) (seen id) ∧ Quiet (held Set.univ prem Set.univ) (seen id) ∧
    ¬ Quiet (held Set.univ prem ({false} \ {false})) (seen id) ∧ Quiet (held Set.univ prem (Set.univ \ {false})) (seen id) := by
  intro prem
  refine ⟨fun x hx y hy d => d ((hx.2 false rfl).trans (hy.2 false rfl).symm),
    fun x hx y hy d => d ((hx.2 true trivial).trans (hy.2 true trivial).symm), fun h => ?_,
    fun x hx y hy d => d ((hx.2 true ⟨trivial, by simp⟩).trans (hy.2 true ⟨trivial, by simp⟩).symm)⟩
  exact h true ⟨trivial, by simp⟩ false ⟨trivial, by simp⟩ (by simp [seen])

/-- Survey, then probe the side the survey names; the wrong probe destroys. -/
def side : Sys (Option (Bool × Bool × Bool)) (Option Bool) (Option Bool) where
  read e s := match e, s with
    | none, some (false, c, _) => some c
    | some d, some (true, c, b) => if c = d then some b else none
    | _, _ => none
  act e s := match e, s with
    | none, some (_, c, b) => some (true, c, b)
    | _, _ => none

/-- Choosing as one goes tells every two of four origins apart; no fixed list does. -/
theorem choosing_helps : let F := {s : Option (Bool × Bool × Bool) | ∃ c b, s = some (false, c, b)}
    (∃ p : Plan (Option Bool) (Option Bool) Unit, ∀ x ∈ F, ∀ y ∈ F, side.log p x = side.log p y → x = y) ∧
    ∀ w, ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ side.out w x = side.out w y := by
  constructor
  · refine ⟨.ask none fun r => .ask r fun _ => .ret (), ?_⟩
    rintro _ ⟨c, b, rfl⟩ _ ⟨c', b', rfl⟩ h
    simp only [Sys.log, side, List.cons.injEq, Option.some.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simpa using h
  · have gone : ∀ w, ∃ c, side.out w (some (true, c, true)) = side.out w (some (true, c, false)) := by
      intro w; induction w with
      | nil => exact ⟨true, rfl⟩
      | cons e w ih =>
        rcases e with _ | d
        · obtain ⟨c, hc⟩ := ih; exact ⟨c, by simpa [Sys.out, side] using hc⟩
        · exact ⟨!d, by simp [Sys.out, side]⟩
    intro w
    suffices ∃ c, side.out w (some (false, c, true)) = side.out w (some (false, c, false)) by
      obtain ⟨c, h⟩ := this; exact ⟨_, ⟨c, true, rfl⟩, _, ⟨c, false, rfl⟩, by simp, h⟩
    cases w with
    | nil => exact ⟨true, rfl⟩
    | cons e w =>
      rcases e with _ | d
      · obtain ⟨c, hc⟩ := gone w; exact ⟨c, by simpa [Sys.out, side] using hc⟩
      · exact ⟨true, by simp [Sys.out, side]⟩

end Rival
