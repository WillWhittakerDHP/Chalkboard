import Mathlib

/-! Questions as a preordered semiring, its largest numerical invariant, and an
infinite family of further invariants indexed by the arity of obstruction. -/

open Classical Finset
noncomputable section
namespace Inq

/-- A finite question: situations, answers, and which answers are acceptable where. -/
structure Quest where
  S : Type
  A : Type
  [fS : Fintype S]
  [fA : Fintype A]
  ok : S → A → Prop
  total : ∀ s, ∃ a, ok s a
attribute [instance] Quest.fS Quest.fA

/-- `I ≼ J`: translate situations of `I` to situations of `J` so that whatever answer is
acceptable there can be decoded, without knowing the situation. Never-used answers are free. -/
def Red (I J : Quest) : Prop :=
  ∃ f : I.S → J.S, ∀ b, (∃ s, J.ok (f s) b) → ∃ a, ∀ s, J.ok (f s) b → I.ok s a
infix:50 " ≼ " => Red
def Eqv (I J : Quest) : Prop := I ≼ J ∧ J ≼ I
infix:50 " ≈≈ " => Eqv

theorem Red.refl (I : Quest) : I ≼ I := ⟨id, fun b _ => ⟨b, fun _ h => h⟩⟩
theorem Red.trans {I J K : Quest} : I ≼ J → J ≼ K → I ≼ K := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩
  refine ⟨g ∘ f, fun c ⟨s, hs⟩ => ?_⟩
  obtain ⟨b, hb⟩ := hg c ⟨f s, hs⟩
  obtain ⟨a, ha⟩ := hf b ⟨s, hb _ hs⟩
  exact ⟨a, fun t ht => ha t (hb _ ht)⟩

/-- Identify which of `n` situations obtains. -/
def num (n : ℕ) : Quest := ⟨Fin n, Fin n, fun s a => s = a, fun s => ⟨s, rfl⟩⟩
/-- Independent conjunction. -/
def mul (I J : Quest) : Quest where
  S := I.S × J.S
  A := I.A × J.A
  ok s a := I.ok s.1 a.1 ∧ J.ok s.2 a.2
  total s := by
    obtain ⟨a, ha⟩ := I.total s.1; obtain ⟨b, hb⟩ := J.total s.2; exact ⟨(a, b), ha, hb⟩
/-- Alternatives: the situation belongs to one question; the answer must say which. -/
def add (I J : Quest) : Quest where
  S := I.S ⊕ J.S
  A := I.A ⊕ J.A
  ok s a := match s, a with
    | .inl s, .inl a => I.ok s a
    | .inr s, .inr a => J.ok s a
    | _, _ => False
  total s := by
    rcases s with s | s
    · obtain ⟨a, ha⟩ := I.total s; exact ⟨.inl a, ha⟩
    · obtain ⟨a, ha⟩ := J.total s; exact ⟨.inr a, ha⟩
infixl:70 " ⊗ " => mul
infixl:65 " ⊕q " => add
/-- Restriction (or any change of situations) along a map. -/
def pull (I : Quest) {T : Type} [Fintype T] (f : T → I.S) : Quest :=
  ⟨T, I.A, fun t a => I.ok (f t) a, fun t => I.total (f t)⟩
def pow (I : Quest) : ℕ → Quest
  | 0 => num 1
  | k + 1 => pow I k ⊗ I

/-! ### The preordered semiring -/

theorem mul_mono {I I' J J' : Quest} : I ≼ I' → J ≼ J' → I ⊗ J ≼ I' ⊗ J' := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩
  refine ⟨fun s => (f s.1, g s.2), ?_⟩
  rintro ⟨a, b⟩ ⟨⟨s, t⟩, h1, h2⟩
  obtain ⟨a', ha⟩ := hf a ⟨s, h1⟩
  obtain ⟨b', hb⟩ := hg b ⟨t, h2⟩
  exact ⟨(a', b'), fun u hu => ⟨ha _ hu.1, hb _ hu.2⟩⟩

theorem add_mono {I I' J J' : Quest} : I ≼ I' → J ≼ J' → I ⊕q J ≼ I' ⊕q J' := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩
  refine ⟨Sum.map f g, ?_⟩
  rintro (a | b) ⟨s | s, h⟩
  · obtain ⟨a', ha⟩ := hf a ⟨s, h⟩
    refine ⟨.inl a', ?_⟩
    rintro (t | t) ht
    · exact ha t ht
    · exact ht.elim
  · exact h.elim
  · exact h.elim
  · obtain ⟨a', ha⟩ := hg b ⟨s, h⟩
    refine ⟨.inr a', ?_⟩
    rintro (t | t) ht
    · exact ht.elim
    · exact ha t ht

/-- Reductions from a pair of bijection-like maps. -/
theorem red_of {I J : Quest} (f : I.S → J.S) (g : J.A → I.A)
    (h : ∀ s b, J.ok (f s) b → I.ok s (g b)) : I ≼ J :=
  ⟨f, fun b _ => ⟨g b, fun s hs => h s b hs⟩⟩

theorem mul_comm' (I J : Quest) : I ⊗ J ≈≈ J ⊗ I :=
  ⟨red_of (I := I ⊗ J) (J := J ⊗ I) Prod.swap Prod.swap fun _ _ h => ⟨h.2, h.1⟩,
   red_of (I := J ⊗ I) (J := I ⊗ J) Prod.swap Prod.swap fun _ _ h => ⟨h.2, h.1⟩⟩
theorem mul_assoc' (I J K : Quest) : I ⊗ J ⊗ K ≈≈ I ⊗ (J ⊗ K) :=
  ⟨red_of (I := I ⊗ J ⊗ K) (J := I ⊗ (J ⊗ K)) (fun s => (s.1.1, s.1.2, s.2))
      (fun s => ((s.1, s.2.1), s.2.2)) fun _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩,
   red_of (I := I ⊗ (J ⊗ K)) (J := I ⊗ J ⊗ K) (fun s => ((s.1, s.2.1), s.2.2))
      (fun s => (s.1.1, s.1.2, s.2)) fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩⟩
theorem one_mul' (I : Quest) : num 1 ⊗ I ≈≈ I :=
  ⟨red_of (I := num 1 ⊗ I) (J := I) Prod.snd (fun a => ((0 : Fin 1), a))
      fun s _ h => ⟨Subsingleton.elim (α := Fin 1) _ _, h⟩,
   red_of (I := I) (J := num 1 ⊗ I) (fun s => ((0 : Fin 1), s)) Prod.snd fun _ _ h => h.2⟩
theorem zero_mul' (I : Quest) : num 0 ⊗ I ≈≈ num 0 :=
  ⟨⟨fun s => s.1, fun _ ⟨s, _⟩ => (Fin.elim0 s.1)⟩,
   ⟨fun s => Fin.elim0 s, fun _ ⟨s, _⟩ => (Fin.elim0 s)⟩⟩
theorem zero_add' (I : Quest) : num 0 ⊕q I ≈≈ I := by
  constructor
  · refine red_of (I := num 0 ⊕q I) (J := I) (Sum.elim (fun s => Fin.elim0 s) id) Sum.inr ?_
    rintro (s | s) b h
    · exact Fin.elim0 s
    · exact h
  · refine ⟨Sum.inr, ?_⟩
    rintro (b | b) ⟨s, h⟩
    · exact h.elim
    · exact ⟨b, fun _ h => h⟩
theorem add_comm' (I J : Quest) : I ⊕q J ≈≈ J ⊕q I := by
  constructor
  · refine red_of (I := I ⊕q J) (J := J ⊕q I) Sum.swap Sum.swap ?_
    rintro (s | s) (b | b) h <;> exact h
  · refine red_of (I := J ⊕q I) (J := I ⊕q J) Sum.swap Sum.swap ?_
    rintro (s | s) (b | b) h <;> exact h
theorem add_assoc' (I J K : Quest) : I ⊕q J ⊕q K ≈≈ I ⊕q (J ⊕q K) := by
  constructor
  · refine red_of (I := I ⊕q J ⊕q K) (J := I ⊕q (J ⊕q K)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _).symm ?_
    rintro ((s | s) | s) (b | b | b) h <;> exact h
  · refine red_of (I := I ⊕q (J ⊕q K)) (J := I ⊕q J ⊕q K) (Equiv.sumAssoc _ _ _).symm
      (Equiv.sumAssoc _ _ _) ?_
    rintro (s | s | s) ((b | b) | b) h <;> exact h
theorem add_mul' (I J K : Quest) : (I ⊕q J) ⊗ K ≈≈ I ⊗ K ⊕q J ⊗ K := by
  constructor
  · refine red_of (I := (I ⊕q J) ⊗ K) (J := I ⊗ K ⊕q J ⊗ K) (Equiv.sumProdDistrib _ _ _)
      (Equiv.sumProdDistrib _ _ _).symm ?_
    rintro ⟨s | s, t⟩ (b | b) h
    · exact h
    · exact h.elim
    · exact h.elim
    · exact h
  · refine red_of (I := I ⊗ K ⊕q J ⊗ K) (J := (I ⊕q J) ⊗ K) (Equiv.sumProdDistrib _ _ _).symm
      (Equiv.sumProdDistrib _ _ _) ?_
    rintro (s | s) ⟨b | b, c⟩ h
    · exact h
    · exact h.1.elim
    · exact h.1.elim
    · exact h
theorem num_add (m n : ℕ) : num m ⊕q num n ≈≈ num (m + n) := by
  constructor
  · refine red_of (I := num m ⊕q num n) (J := num (m + n)) finSumFinEquiv finSumFinEquiv.symm ?_
    rintro s b (h : finSumFinEquiv s = b)
    subst h
    refine (congrArg (fun z : Fin m ⊕ Fin n => (num m ⊕q num n).ok s z)
      (finSumFinEquiv.symm_apply_apply s)).mpr ?_
    rcases s with s | s <;> exact rfl
  · refine red_of (I := num (m + n)) (J := num m ⊕q num n) finSumFinEquiv.symm finSumFinEquiv ?_
    intro s b h
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
    have h' : (num m ⊕q num n).ok s b :=
      (congrArg (fun z : Fin m ⊕ Fin n => (num m ⊕q num n).ok z b)
        (finSumFinEquiv.symm_apply_apply s)).mp h
    rcases s with s | s <;> rcases b with b | b
    · exact congrArg (fun x => finSumFinEquiv (Sum.inl x)) (show s = b from h')
    · exact h'.elim
    · exact h'.elim
    · exact congrArg (fun x => finSumFinEquiv (Sum.inr x)) (show s = b from h')

/-- Archimedean bound. -/
theorem red_card (I : Quest) : I ≼ num (Fintype.card I.S) := by
  refine ⟨Fintype.equivFin I.S, fun b ⟨s, hs⟩ => ?_⟩
  obtain ⟨a, ha⟩ := I.total s
  refine ⟨a, fun t ht => ?_⟩
  have : t = s := (Fintype.equivFin I.S).injective
    ((show Fintype.equivFin I.S t = b from ht).trans (show Fintype.equivFin I.S s = b from hs).symm)
  exact this ▸ ha
theorem one_red (I : Quest) (s : I.S) : num 1 ≼ I :=
  red_of (I := num 1) (fun _ => s) (fun _ => (0 : Fin 1)) fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _
/-- The order on numerals is the usual one: with the laws above this makes finite
questions a semiring with a Strassen preorder. -/
theorem num_red {m n : ℕ} : num m ≼ num n ↔ m ≤ n := by
  constructor
  · rintro ⟨f, hf⟩
    have : Function.Injective f := fun s t h => by
      obtain ⟨a, ha⟩ := hf (f s) ⟨s, rfl⟩
      exact (show s = a from ha s rfl).trans (show t = a from ha t h.symm).symm
    simpa using Fintype.card_le_of_injective (α := Fin m) (β := Fin n) f this
  · intro h
    refine ⟨Fin.castLE h, fun b ⟨s, hs⟩ => ⟨s, fun t ht => ?_⟩⟩
    exact Fin.castLE_injective h
      ((show Fin.castLE h t = b from ht).trans (show Fin.castLE h s = b from hs).symm)

theorem pull_red (I : Quest) {T : Type} [Fintype T] (f : T → I.S) : pull I f ≼ I :=
  red_of (I := pull I f) f id fun _ _ h => h
/-- Asking the same question twice about the *same* situation is worth asking once. -/
theorem same_twice (I : Quest) : pull (I ⊗ I) (fun s : I.S => (s, s)) ≈≈ I :=
  ⟨red_of (I := pull (I ⊗ I) (fun s : I.S => (s, s))) id (fun a => (a, a)) fun _ _ h => ⟨h, h⟩,
   red_of (J := pull (I ⊗ I) (fun s : I.S => (s, s))) id Prod.fst fun _ _ h => h.1⟩

/-! ### Fractional cost -/

def Feas (I : Quest) (w : I.A → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∀ s, 1 ≤ ∑ a, if I.ok s a then w a else 0
def cost (I : Quest) : ℝ := sInf {W | ∃ w, Feas I w ∧ ∑ a, w a = W}

theorem feas_one (I : Quest) : Feas I (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun s => ?_⟩
  obtain ⟨a, ha⟩ := I.total s
  have := single_le_sum (f := fun a => if I.ok s a then (1 : ℝ) else 0)
    (fun a _ => by split_ifs <;> norm_num) (mem_univ a)
  simpa [ha] using this
theorem cost_le {I : Quest} {w : I.A → ℝ} (h : Feas I w) : cost I ≤ ∑ a, w a :=
  csInf_le ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact sum_nonneg fun a _ => hw.1 a⟩ ⟨w, h, rfl⟩
theorem le_cost {I : Quest} {c : ℝ} (h : ∀ w, Feas I w → c ≤ ∑ a, w a) : c ≤ cost I :=
  le_csInf ⟨_, _, feas_one I, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)
theorem cost_nonneg (I : Quest) : 0 ≤ cost I :=
  le_cost fun w hw => sum_nonneg fun a _ => hw.1 a
theorem one_le_cost (I : Quest) (s : I.S) : 1 ≤ cost I :=
  le_cost fun w hw => (hw.2 s).trans <| sum_le_sum fun a _ => by
    split_ifs; exacts [le_rfl, hw.1 a]

theorem cost_mono {I J : Quest} (h : I ≼ J) : cost I ≤ cost J := by
  obtain ⟨f, hf⟩ := h
  refine le_cost fun w hw => ?_
  by_cases hS : Nonempty I.S
  · obtain ⟨s0⟩ := hS
    obtain ⟨a0, -⟩ := I.total s0
    have : ∀ b, ∃ a, ∀ s, J.ok (f s) b → I.ok s a := fun b => by
      by_cases hb : ∃ s, J.ok (f s) b
      · exact hf b hb
      · exact ⟨a0, fun s hs => (hb ⟨s, hs⟩).elim⟩
    choose g hg using this
    have hv : Feas I (fun a => ∑ b, if g b = a then w b else 0) := by
      refine ⟨fun a => sum_nonneg fun b _ => by split_ifs; exacts [hw.1 b, le_rfl], fun s => ?_⟩
      calc (1 : ℝ) ≤ _ := hw.2 (f s)
        _ ≤ ∑ b, if I.ok s (g b) then w b else 0 := sum_le_sum fun b _ => by
            by_cases h : J.ok (f s) b
            · simp [h, hg b s h]
            · simp only [h, ite_false]; split_ifs; exacts [hw.1 b, le_rfl]
        _ = ∑ b, ∑ a, if I.ok s a then (if g b = a then w b else 0) else 0 := by
            refine sum_congr rfl fun b _ => ?_
            rw [sum_eq_single (g b)]
            · simp
            · intro a _ ha; simp [Ne.symm ha]
            · simp
        _ = _ := by
            rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
            split_ifs <;> simp
    refine (cost_le hv).trans (le_of_eq ?_)
    rw [sum_comm]; simp
  · have : Feas I (fun _ => 0) := ⟨fun _ => le_rfl, fun s => (hS ⟨s⟩).elim⟩
    exact (cost_le this).trans (by simpa using sum_nonneg fun a _ => hw.1 a)

theorem cost_num (n : ℕ) : cost (num n) = n := by
  apply le_antisymm
  · refine (cost_le (feas_one _)).trans (le_of_eq ?_)
    change ∑ _a : Fin n, (1 : ℝ) = n
    simp
  · refine le_cost fun w hw => ?_
    have h1 : ∀ s : Fin n, 1 ≤ w s := fun s => by
      have := hw.2 s
      refine this.trans_eq ((sum_eq_single (s : (num n).A) (fun a _ h => ite_eq_right ?_) ?_).trans
        (ite_eq_left rfl))
      · exact fun e : s = a => h e.symm
      · exact fun h => absurd (mem_univ _) h
    change (n : ℝ) ≤ ∑ a : Fin n, w a
    calc (n : ℝ) = ∑ _a : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun a _ => h1 a

theorem cost_add (I J : Quest) : cost (I ⊕q J) = cost I + cost J := by
  have key : ∀ w : I.A ⊕ J.A → ℝ, Feas (I ⊕q J) w ↔
      Feas I (fun a => w (.inl a)) ∧ Feas J (fun a => w (.inr a)) := by
    intro w
    have e1 : ∀ s, (∑ a, if (I ⊕q J).ok (.inl s) a then w a else 0)
        = ∑ a, if I.ok s a then w (.inl a) else 0 := fun s => by
      change (∑ a : I.A ⊕ J.A, _) = _
      rw [Fintype.sum_sum_type]; simp [add]; rfl
    have e2 : ∀ s, (∑ a, if (I ⊕q J).ok (.inr s) a then w a else 0)
        = ∑ a, if J.ok s a then w (.inr a) else 0 := fun s => by
      change (∑ a : I.A ⊕ J.A, _) = _
      rw [Fintype.sum_sum_type]; simp [add]; rfl
    constructor
    · intro h
      exact ⟨⟨fun a => h.1 _, fun s => (e1 s) ▸ h.2 (.inl s)⟩,
        ⟨fun a => h.1 _, fun s => (e2 s) ▸ h.2 (.inr s)⟩⟩
    · rintro ⟨h, h'⟩
      refine ⟨?_, ?_⟩
      · rintro (a | a); exacts [h.1 a, h'.1 a]
      · rintro (s | s); exacts [(e1 s).symm ▸ h.2 s, (e2 s).symm ▸ h'.2 s]
  have tot : ∀ w : I.A ⊕ J.A → ℝ, (∑ a : (I ⊕q J).A, w a) = ∑ a, w (.inl a) + ∑ a, w (.inr a) :=
    fun w => Fintype.sum_sum_type w
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_cost fun v hv => ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_cost fun u hu => ?_
    rw [sub_le_iff_le_add]
    exact (cost_le ((key (Sum.elim v u)).2 ⟨hv, hu⟩)).trans_eq
      ((tot (Sum.elim v u)).trans (add_comm _ _))
  · refine le_cost fun w hw => ?_
    exact (add_le_add (cost_le ((key w).1 hw).1) (cost_le ((key w).1 hw).2)).trans_eq (tot w).symm

/-- Multiplicativity, proved on the covering side alone (no linear-programming duality). -/
theorem cost_mul (I J : Quest) : cost (I ⊗ J) = cost I * cost J := by
  have pr : ∀ (w : I.A × J.A → ℝ) s t, (∑ a : (I ⊗ J).A, if (I ⊗ J).ok (s, t) a then w a else 0)
      = ∑ a, if I.ok s a then (∑ b, if J.ok t b then w (a, b) else 0) else 0 := by
    intro w s t
    change (∑ a : I.A × J.A, _) = _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : I.ok s a <;> simp [mul, h]
  have tot : ∀ w : I.A × J.A → ℝ, (∑ a : (I ⊗ J).A, w a) = ∑ a, ∑ b, w (a, b) :=
    fun w => Fintype.sum_prod_type w
  apply le_antisymm
  · -- product weights
    have step : ∀ u, Feas I u → ∀ v, Feas J v → cost (I ⊗ J) ≤ (∑ a, u a) * ∑ b, v b := by
      intro u hu v hv
      have : Feas (I ⊗ J) (fun p => u p.1 * v p.2) := by
        refine ⟨fun p => mul_nonneg (hu.1 _) (hv.1 _), ?_⟩
        rintro ⟨s, t⟩
        refine ((hu.2 s).trans (sum_le_sum fun a _ => ?_)).trans_eq (pr (fun p => u p.1 * v p.2) s t).symm
        split_ifs
        · have : (∑ b, if J.ok t b then u a * v b else 0) = u a * ∑ b, if J.ok t b then v b else 0 := by
            rw [mul_sum]; exact sum_congr rfl fun b _ => by split_ifs <;> simp
          rw [this]; exact le_mul_of_one_le_right (hu.1 a) (hv.2 t)
        · exact le_rfl
      exact (cost_le this).trans_eq ((tot fun p => u p.1 * v p.2).trans (sum_mul_sum _ _ _ _).symm)
    by_cases hS : Nonempty I.S
    · obtain ⟨s0⟩ := hS
      have hI : 0 < cost I := zero_lt_one.trans_le (one_le_cost I s0)
      have h1 : ∀ u, Feas I u → cost (I ⊗ J) ≤ (∑ a, u a) * cost J := fun u hu => by
        have hu0 : 0 < ∑ a, u a := hI.trans_le (cost_le hu)
        rw [← div_le_iff₀' hu0]
        exact le_cost fun v hv => by rw [div_le_iff₀' hu0]; exact step u hu v hv
      rcases (cost_nonneg J).eq_or_lt with h | h
      · have := h1 _ (feas_one I); rw [← h] at this ⊢; simpa using this
      · rw [← div_le_iff₀ h]
        exact le_cost fun u hu => by rw [div_le_iff₀ h]; exact h1 u hu
    · have : Feas (I ⊗ J) (fun _ => 0) := ⟨fun _ => le_rfl, fun s => (hS ⟨s.1⟩).elim⟩
      refine (cost_le this).trans ?_
      simpa using mul_nonneg (cost_nonneg I) (cost_nonneg J)
  · refine le_cost fun w hw => ?_
    rcases (cost_nonneg I).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact sum_nonneg fun a _ => hw.1 a
    -- average over the first answer
    have hv : Feas J (fun b => (∑ a, w (a, b)) / cost I) := by
      refine ⟨fun b => div_nonneg (sum_nonneg fun a _ => hw.1 _) h.le, fun t => ?_⟩
      have hu : Feas I (fun a => ∑ b, if J.ok t b then w (a, b) else 0) := by
        refine ⟨fun a => sum_nonneg fun b _ => by split_ifs; exacts [hw.1 _, le_rfl], fun s => ?_⟩
        exact (hw.2 (s, t)).trans_eq (pr w s t)
      have e : (∑ b, if J.ok t b then (∑ a, w (a, b)) / cost I else 0)
          = (∑ a, ∑ b, if J.ok t b then w (a, b) else 0) / cost I := by
        rw [sum_comm, sum_div]
        exact sum_congr rfl fun b _ => by split_ifs <;> simp
      rw [e, le_div_iff₀ h, one_mul]; exact cost_le hu
    have := cost_le hv
    rw [← sum_div, le_div_iff₀ h] at this
    rw [mul_comm]; exact this.trans_eq (sum_comm.trans (tot w).symm)

/-! ### Spectral points, and `cost` as the largest one -/

structure Spectral (φ : Quest → ℝ) : Prop where
  mono : ∀ {I J}, I ≼ J → φ I ≤ φ J
  add : ∀ I J, φ (I ⊕q J) = φ I + φ J
  mul : ∀ I J, φ (I ⊗ J) = φ I * φ J
  num : ∀ n, φ (num n) = n

theorem cost_spectral : Spectral cost := ⟨cost_mono, cost_add, cost_mul, cost_num⟩

theorem Spectral.pow {φ} (h : Spectral φ) (I : Quest) (k : ℕ) : φ (pow I k) = φ I ^ k := by
  induction k with
  | zero => exact (h.num 1).trans (by simp)
  | succ k ih => rw [Inq.pow, h.mul, ih, pow_succ]

/-- Fewest answers that suffice. -/
def rank (I : Quest) : ℕ := sInf {n | I ≼ num n}
theorem red_rank (I : Quest) : I ≼ num (rank I) := 
  Nat.sInf_mem (s := {n | I ≼ num n}) ⟨_, red_card I⟩
theorem Spectral.le_rank {φ} (h : Spectral φ) (I : Quest) : φ I ≤ rank I :=
  (h.mono (red_rank I)).trans_eq (h.num _)

/-- Greedy choice: `t` answers leave at most a `(1-1/W)^t` fraction unanswered. -/
theorem greedy (I : Quest) {w} (hw : Feas I w) (hW : 0 < ∑ a, w a) (t : ℕ) :
    ∃ c : Fin t → I.A, ((univ.filter fun s => ∀ i, ¬ I.ok s (c i)).card : ℝ)
      ≤ Fintype.card I.S * Real.exp (-(t / ∑ a, w a)) := by
  induction t with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ t ih =>
    obtain ⟨c, hc⟩ := ih
    set W := ∑ a, w a
    set R := univ.filter fun s => ∀ i, ¬ I.ok s (c i)
    have h1 : (R.card : ℝ) ≤ ∑ a, w a * ((R.filter fun s => I.ok s a).card : ℝ) := by
      calc (R.card : ℝ) = ∑ _s ∈ R, (1 : ℝ) := by simp
        _ ≤ ∑ s ∈ R, ∑ a, if I.ok s a then w a else 0 := sum_le_sum fun s _ => hw.2 s
        _ = _ := by
          rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∃ a, (R.card : ℝ) / W ≤ ((R.filter fun s => I.ok s a).card : ℝ) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a0, -, ha0⟩ : ∃ a ∈ (univ : Finset I.A), 0 < w a := by
        by_contra hn
        push Not at hn
        exact absurd hW (not_lt.2 (sum_nonpos hn))
      have : ∑ a, w a * ((R.filter fun s => I.ok s a).card : ℝ) < ∑ a, w a * (R.card / W) :=
        sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hcon a).le (hw.1 a))
          ⟨a0, mem_univ _, mul_lt_mul_of_pos_left (hcon a0) ha0⟩
      rw [← sum_mul, mul_div_cancel₀ _ hW.ne'] at this
      linarith
    obtain ⟨a, ha⟩ := h2
    refine ⟨Fin.snoc (α := fun _ => I.A) c a, ?_⟩
    have h3 : (univ.filter fun s => ∀ i, ¬ I.ok s (Fin.snoc (α := fun _ => I.A) c a i))
        = R.filter fun s => ¬ I.ok s a := by
      ext s; simp [R, Fin.forall_fin_succ']
    have h4 := card_filter_add_card_filter_not (s := R) (fun s => I.ok s a)
    have h4' : ((R.filter fun s => I.ok s a).card : ℝ) + (R.filter fun s => ¬ I.ok s a).card
        = R.card := by exact_mod_cast h4
    rw [h3]
    have h5 : 1 - 1 / W ≤ Real.exp (-(1 / W)) := by linarith [Real.add_one_le_exp (-(1 / W))]
    calc ((R.filter fun s => ¬ I.ok s a).card : ℝ) ≤ R.card * (1 - 1 / W) := by
            have : (R.card : ℝ) * (1 - 1 / W) = R.card - R.card / W := by ring
            linarith
      _ ≤ R.card * Real.exp (-(1 / W)) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      _ ≤ (Fintype.card I.S * Real.exp (-(t / W))) * Real.exp (-(1 / W)) :=
            mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = _ := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

theorem red_of_cover (I : Quest) {t : ℕ} (c : Fin t → I.A) (h : ∀ s, ∃ i, I.ok s (c i)) :
    I ≼ num t := by
  choose f hf using h
  exact ⟨f, fun b _ => ⟨c b, fun s hs => (show f s = b from hs) ▸ hf s⟩⟩

theorem rank_le (I : Quest) (s0 : I.S) : (rank I : ℝ) ≤ cost I * Real.log (Fintype.card I.S) + 1 := by
  have hn : (1 : ℝ) ≤ Fintype.card I.S := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨s0⟩
  set L := Real.log (Fintype.card I.S)
  have hL : 0 ≤ L := Real.log_nonneg hn
  have main : ∀ w, Feas I w → (rank I : ℝ) ≤ (∑ a, w a) * L + 1 := by
    intro w hw
    have hW : 0 < ∑ a, w a := zero_lt_one.trans_le ((one_le_cost I s0).trans (cost_le hw))
    set W := ∑ a, w a
    obtain ⟨c, hc⟩ := greedy I hw hW (⌊W * L⌋₊ + 1)
    have ht : W * L < ((⌊W * L⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have h1 : (Fintype.card I.S : ℝ) * Real.exp (-(((⌊W * L⌋₊ + 1 : ℕ) : ℝ) / W)) < 1 := by
      have : L < ((⌊W * L⌋₊ + 1 : ℕ) : ℝ) / W := by rw [lt_div_iff₀ hW]; linarith
      calc _ < (Fintype.card I.S : ℝ) * Real.exp (-L) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by linarith)
        _ = 1 := by rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
    have h2 := hc.trans_lt h1
    have h3 : (univ.filter fun s => ∀ i, ¬ I.ok s (c i)) = ∅ := by
      rw [← card_eq_zero]; exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast h2)
    have h4 : ∀ s, ∃ i, I.ok s (c i) := fun s => by
      by_contra hs; push Not at hs
      exact absurd (mem_filter.2 ⟨mem_univ s, hs⟩) (by rw [h3]; simp)
    have h5 : rank I ≤ ⌊W * L⌋₊ + 1 := Nat.sInf_le (red_of_cover I c h4)
    have h6 : (⌊W * L⌋₊ : ℝ) ≤ W * L := Nat.floor_le (mul_nonneg hW.le hL)
    have : (rank I : ℝ) ≤ (⌊W * L⌋₊ : ℝ) + 1 := by exact_mod_cast h5
    linarith
  rcases hL.eq_or_lt with h | h
  · have := main _ (feas_one I); rw [← h] at this ⊢; simpa using this
  · have : ((rank I : ℝ) - 1) / L ≤ cost I := le_cost fun w hw => by
      rw [div_le_iff₀ h]; linarith [main w hw]
    rw [div_le_iff₀ h] at this; linarith

theorem card_pow (I : Quest) (k : ℕ) : Fintype.card (pow I k).S = Fintype.card I.S ^ k := by
  induction k with
  | zero => exact Fintype.card_fin 1
  | succ k ih =>
    change Fintype.card ((pow I k).S × I.S) = _
    rw [Fintype.card_prod, ih, pow_succ]
def powPt (I : Quest) (s0 : I.S) : (k : ℕ) → (pow I k).S
  | 0 => (0 : Fin 1)
  | k + 1 => (powPt I s0 k, s0)

theorem rank_pow_le (I : Quest) (s0 : I.S) (k : ℕ) :
    (rank (pow I k) : ℝ) ≤ cost I ^ k * (k * Real.log (Fintype.card I.S) + 1) := by
  have h := rank_le (pow I k) (powPt I s0 k)
  rw [cost_spectral.pow, card_pow, Nat.cast_pow, Real.log_pow] at h
  have := one_le_pow₀ (one_le_cost I s0) (n := k)
  linarith

theorem root_lim (L : ℝ) (hL : 0 ≤ L) :
    Filter.Tendsto (fun k : ℕ => ((k : ℝ) * L + 1) ^ ((1 : ℝ) / k)) Filter.atTop (nhds 1) := by
  -- squeeze between 1 and ((L+1) * k)^(1/k)
  have hk : Filter.Tendsto (fun k : ℕ => ((k : ℝ)) ^ ((1 : ℝ) / k)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hc : Filter.Tendsto (fun k : ℕ => (L + 1) ^ ((1 : ℝ) / k)) Filter.atTop (nhds 1) := by
    have := (Real.continuous_const_rpow (a := L + 1) (by linarith)).tendsto 0
    simpa [Function.comp_def] using this.comp tendsto_one_div_atTop_nhds_zero_nat
  have hb := hc.mul hk
  rw [one_mul] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards with k
    exact Real.one_le_rpow (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL]) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)

/-- **Asymptotic price.** Answers needed per instance, for many independent instances. -/
theorem rank_limit (I : Quest) (s0 : I.S) :
    Filter.Tendsto (fun k : ℕ => (rank (pow I k) : ℝ) ^ ((1 : ℝ) / k)) Filter.atTop
      (nhds (cost I)) := by
  have hL : 0 ≤ Real.log (Fintype.card I.S) := Real.log_natCast_nonneg _
  have hc := cost_nonneg I
  have hu := (root_lim _ hL).const_mul (cost I)
  rw [mul_one] at hu
  have root : ∀ k : ℕ, 1 ≤ k → (cost I ^ k) ^ ((1 : ℝ) / k) = cost I := fun k hk => by
    rw [one_div]; exact Real.pow_rpow_inv_natCast hc (by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have := cost_spectral.le_rank (pow I k)
    rw [cost_spectral.pow] at this
    calc cost I = _ := (root k hk).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) this (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    calc _ ≤ _ := Real.rpow_le_rpow (Nat.cast_nonneg _) (rank_pow_le I s0 k) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), root k hk]

/-- **Maximality.** Every numerical invariant respecting reduction, alternatives and
independent conjunction is bounded by `cost`. -/
theorem cost_greatest {φ : Quest → ℝ} (h : Spectral φ) (I : Quest) : φ I ≤ cost I := by
  by_cases hS : Nonempty I.S
  · obtain ⟨s0⟩ := hS
    have h0 : 0 ≤ φ I := by
      have := h.mono (one_red I s0); rw [h.num] at this; push_cast at this; linarith
    refine ge_of_tendsto (rank_limit I s0) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have := h.le_rank (pow I k)
    rw [h.pow] at this
    calc φ I = (φ I ^ k) ^ ((1 : ℝ) / k) := by
          rw [one_div]; exact (Real.pow_rpow_inv_natCast h0 (by omega)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) this (by positivity)
  · have : I ≼ num 0 := ⟨fun s => (hS ⟨s⟩).elim, fun _ ⟨s, _⟩ => (hS ⟨s⟩).elim⟩
    have := h.mono this; rw [h.num] at this
    exact (by simpa using this : φ I ≤ 0).trans (cost_nonneg I)

/-! ### Arity completion -/

/-- `X` passes every test of joint answerability on at most `r` situations. -/
def Good (r : ℕ) (I : Quest) (X : Set I.S) : Prop :=
  ∀ Y : Finset I.S, ↑Y ⊆ X → Y.Nonempty → Y.card ≤ r → ∃ a, ∀ s ∈ Y, I.ok s a
/-- Forget obstructions that need more than `r` situations. -/
def flag (r : ℕ) (I : Quest) : Quest where
  S := I.S
  A := Set I.S
  fA := Fintype.ofFinite _
  ok s X := s ∈ X ∧ Good r I X
  total s := ⟨{s}, rfl, fun Y hY _ _ => by
    obtain ⟨a, ha⟩ := I.total s
    exact ⟨a, fun t ht => (show t = s from hY ht) ▸ ha⟩⟩

theorem flag_red (r : ℕ) (I : Quest) : flag r I ≼ I :=
  ⟨id, fun b _ => ⟨{s | I.ok s b}, fun _ hs => ⟨hs, fun _ hY _ _ => ⟨b, fun _ ht => hY ht⟩⟩⟩⟩

theorem flag_mono (r : ℕ) {I J : Quest} : I ≼ J → flag r I ≼ flag r J := by
  rintro ⟨f, hf⟩
  refine ⟨f, fun X ⟨_, _, hX⟩ => ⟨f ⁻¹' X, fun s hs => ⟨hs.1, fun Y hY hne hc => ?_⟩⟩⟩
  obtain ⟨b, hb⟩ := hX (Y.image f) (by rw [coe_image]; exact Set.image_subset_iff.2 hY) (hne.image f)
    (card_image_le.trans hc)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨a, ha⟩ := hf b ⟨y, hb _ (mem_image_of_mem f hy)⟩
  exact ⟨a, fun s hs => ha s (hb _ (mem_image_of_mem f hs))⟩

theorem good_image {I J : Quest} {r : ℕ} {Z : Set I.S} (p : I.S → J.S)
    (hp : ∀ a, ∃ b, ∀ s, I.ok s a → J.ok (p s) b) (hZ : Good r I Z) : Good r J (p '' Z) := by
  intro Y hY hne hc
  have : ∀ y : Y, ∃ z ∈ Z, p z = y := fun y => hY y.2
  choose g hg hpg using this
  obtain ⟨a, ha⟩ := hZ (univ.image g) (by rintro _ h; simp at h; obtain ⟨y, hy, rfl⟩ := h; exact hg _)
    (by obtain ⟨y, hy⟩ := hne; exact ⟨g ⟨y, hy⟩, mem_image_of_mem _ (mem_univ _)⟩)
    (card_image_le.trans (by simpa using hc))
  obtain ⟨b, hb⟩ := hp a
  refine ⟨b, fun y hy => ?_⟩
  have := hb _ (ha (g ⟨y, hy⟩) (mem_image_of_mem _ (mem_univ _)))
  rwa [hpg] at this

theorem flag_mul (r : ℕ) (I J : Quest) : flag r (I ⊗ J) ≈≈ flag r I ⊗ flag r J := by
  constructor
  · refine ⟨id, ?_⟩
    rintro ⟨(X : Set I.S), (X' : Set J.S)⟩ ⟨_, ⟨_, hX⟩, ⟨_, hX'⟩⟩
    replace hX : Good r I X := hX
    replace hX' : Good r J X' := hX'
    refine ⟨{p : I.S × J.S | p.1 ∈ (X : Set I.S) ∧ p.2 ∈ (X' : Set J.S)}, fun s hs => ⟨⟨hs.1.1, hs.2.1⟩, fun Y hY hne hc => ?_⟩⟩
    obtain ⟨a, ha⟩ := hX (Y.image Prod.fst)
      (by intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hx)
          exact (hY hp).1) (hne.image _) (card_image_le.trans hc)
    obtain ⟨b, hb⟩ := hX' (Y.image Prod.snd)
      (by intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hx)
          exact (hY hp).2) (hne.image _) (card_image_le.trans hc)
    exact ⟨(a, b), fun s hs => ⟨ha _ (mem_image_of_mem _ hs), hb _ (mem_image_of_mem _ hs)⟩⟩
  · refine ⟨id, ?_⟩
    rintro (Z : Set (I ⊗ J).S) ⟨_, _, hZ⟩
    refine ⟨(Prod.fst '' Z, Prod.snd '' Z), fun s hs => ⟨⟨⟨s, hs.1, rfl⟩, ?_⟩, ⟨⟨s, hs.1, rfl⟩, ?_⟩⟩⟩
    · exact good_image (I := I ⊗ J) (J := I) Prod.fst (fun a => ⟨a.1, fun _ h => h.1⟩) hZ
    · exact good_image (I := I ⊗ J) (J := J) Prod.snd (fun a => ⟨a.2, fun _ h => h.2⟩) hZ

theorem pair_ok {I : Quest} {r : ℕ} (hr : 2 ≤ r) {Z : Set I.S} (hZ : Good r I Z) {s t : I.S}
    (hs : s ∈ Z) (ht : t ∈ Z) : ∃ a, I.ok s a ∧ I.ok t a := by
  obtain ⟨a, ha⟩ := hZ {s, t} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    ⟨s, by simp⟩ (card_le_two.trans hr)
  exact ⟨a, ha s (by simp), ha t (by simp)⟩

theorem flag_add {r : ℕ} (hr : 2 ≤ r) (I J : Quest) : flag r (I ⊕q J) ≈≈ flag r I ⊕q flag r J := by
  constructor
  · refine ⟨id, ?_⟩
    rintro (X | X) ⟨s | s, h⟩
    · refine ⟨Sum.inl '' X, ?_⟩
      rintro (t | t) ht
      · exact ⟨⟨t, ht.1, rfl⟩, good_image (I := I) (J := I ⊕q J) Sum.inl
          (fun a => ⟨.inl a, fun _ h => h⟩) ht.2⟩
      · exact ht.elim
    · exact h.elim
    · exact h.elim
    · refine ⟨Sum.inr '' X, ?_⟩
      rintro (t | t) ht
      · exact ht.elim
      · exact ⟨⟨t, ht.1, rfl⟩, good_image (I := J) (J := I ⊕q J) Sum.inr
          (fun a => ⟨.inr a, fun _ h => h⟩) ht.2⟩
  · refine ⟨id, ?_⟩
    rintro (Z : Set (I ⊕q J).S) ⟨s, hs, hZ⟩
    have hs' : s ∈ Z := hs
    rcases s with s | s
    · refine ⟨.inl (Sum.inl ⁻¹' Z), ?_⟩
      rintro (t | t) ⟨ht, -⟩
      · refine ⟨ht, fun Y hY hne hc => ?_⟩
        obtain ⟨a, ha⟩ := hZ (Finset.image (β := (I ⊕q J).S) Sum.inl Y)
          (fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hx); exact hY hy)
          (hne.image _) (card_image_le.trans hc)
        rcases a with a | a
        · exact ⟨a, fun y hy => ha _ (mem_image_of_mem _ hy)⟩
        · obtain ⟨y, hy⟩ := hne; exact (ha _ (mem_image_of_mem _ hy)).elim
      · obtain ⟨a | a, h1, h2⟩ := pair_ok hr hZ hs' ht
        exacts [h2.elim, h1.elim]
    · refine ⟨.inr (Sum.inr ⁻¹' Z), ?_⟩
      rintro (t | t) ⟨ht, -⟩
      · obtain ⟨a | a, h1, h2⟩ := pair_ok hr hZ hs' ht
        exacts [h1.elim, h2.elim]
      · refine ⟨ht, fun Y hY hne hc => ?_⟩
        obtain ⟨a, ha⟩ := hZ (Finset.image (β := (I ⊕q J).S) Sum.inr Y)
          (fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hx); exact hY hy)
          (hne.image _) (card_image_le.trans hc)
        rcases a with a | a
        · obtain ⟨y, hy⟩ := hne; exact (ha _ (mem_image_of_mem _ hy)).elim
        · exact ⟨a, fun y hy => ha _ (mem_image_of_mem _ hy)⟩

theorem num_flag {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : num n ≼ flag r (num n) := by
  refine ⟨id, fun Z ⟨s, hs, hZ⟩ => ⟨s, fun t ht => ?_⟩⟩
  obtain ⟨a, h1, h2⟩ := pair_ok hr hZ ht.1 hs
  exact (show t = a from h1).trans (show s = a from h2).symm

/-- Cost after forgetting obstructions of arity above `r`. -/
def costAt (r : ℕ) (I : Quest) : ℝ := cost (flag r I)

/-- **A family of invariants.** For each `r ≥ 2`, `costAt r` is a spectral point. -/
theorem costAt_spectral {r : ℕ} (hr : 2 ≤ r) : Spectral (costAt r) where
  mono h := cost_mono (flag_mono r h)
  add I J := by
    rw [costAt, le_antisymm (cost_mono (flag_add hr I J).1) (cost_mono (flag_add hr I J).2)]
    exact cost_add _ _
  mul I J := by
    rw [costAt, le_antisymm (cost_mono (flag_mul r I J).1) (cost_mono (flag_mul r I J).2)]
    exact cost_mul _ _
  num n := by
    rw [costAt, le_antisymm (cost_mono (flag_red r (num n))) (cost_mono (num_flag hr n))]
    exact cost_num n

/-- At `r = 1` alternatives are no longer respected. -/
theorem costAt_one_fails : ¬ Spectral (costAt 1) := by
  intro h
  have h2 := h.num 2
  have : flag 1 (num 2) ≼ num 1 := by
    refine red_of (I := flag 1 (num 2)) (J := num 1) (fun _ => (0 : Fin 1)) (fun _ => Set.univ) ?_
    refine fun s _ _ => ⟨trivial, fun Y _ hne hc => ?_⟩
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, fun t ht => card_le_one.1 hc t ht y hy⟩
  have := cost_mono this
  rw [cost_num] at this
  change cost (flag 1 (num 2)) = _ at h2
  rw [h2] at this; norm_num at this

/-! ### Hollow questions -/

/-- `n+2` situations; answer `a` is acceptable everywhere except at `a`. Any `n+1`
situations share an answer; all `n+2` do not. -/
def hollow (n : ℕ) : Quest :=
  ⟨Fin (n + 2), Fin (n + 2), fun s a => s ≠ a, fun s => (exists_ne s).imp fun _ h => h.symm⟩

theorem cost_hollow (n : ℕ) : cost (hollow n) = (n + 2) / (n + 1) := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have e : ∀ (w : Fin (n + 2) → ℝ) (s : Fin (n + 2)),
      (∑ a : (hollow n).A, if (hollow n).ok s a then w a else 0) = (∑ a : Fin (n + 2), w a) - w s := by
    intro w s
    have h := sum_erase_add (univ : Finset (Fin (n + 2))) w (mem_univ s)
    rw [eq_sub_iff_add_eq, ← h, ← filter_ne, sum_filter]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases hs : s = a
    · rw [ite_eq_right (fun h : (hollow n).ok s a => h hs), ite_eq_right (fun h => h hs)]
    · rw [ite_eq_left (show (hollow n).ok s a from hs), ite_eq_left hs]
  apply le_antisymm
  · have : Feas (hollow n) (fun _ => 1 / (n + 1)) := by
      refine ⟨fun _ => by positivity, fun s => ?_⟩
      refine le_of_le_of_eq ?_ (e (fun _ => (1 / (n + 1) : ℝ)) s).symm
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp; linarith
    refine (cost_le this).trans (le_of_eq ?_)
    change ∑ _a : Fin (n + 2), (1 / (n + 1) : ℝ) = _
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · refine le_cost fun w hw => ?_
    have h1 : ∀ s : Fin (n + 2), 1 ≤ (∑ a : Fin (n + 2), w a) - (w : Fin (n + 2) → ℝ) s :=
      fun s => (hw.2 s).trans_eq (e w s)
    have h2 := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin (n + 2)))) => h1 s
    rw [sum_sub_distrib (s := (univ : Finset (Fin (n + 2)))) (fun _ => ∑ a : Fin (n + 2), w a)
      (fun s : Fin (n + 2) => w s)] at h2
    simp only [ sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    change _ ≤ ∑ a : Fin (n + 2), w a
    rw [div_le_iff₀ hpos]; linarith

theorem costAt_hollow_small {r n : ℕ} (h : r < n + 2) : costAt r (hollow n) = 1 := by
  apply le_antisymm
  · have : flag r (hollow n) ≼ num 1 := by
      refine red_of (I := flag r (hollow n)) (J := num 1) (fun _ => (0 : Fin 1)) (fun _ => Set.univ) ?_
      refine fun s _ _ => ⟨trivial, fun Y _ _ hc => ?_⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin (n + 2), a ∉ (Y : Finset (Fin (n + 2))) := by
        by_contra hcon; push Not at hcon
        have h1 : (Y : Finset (Fin (n + 2))) = univ := eq_univ_iff_forall.2 hcon
        have h2 : Finset.card (α := Fin (n + 2)) Y = n + 2 :=
          (congrArg (Finset.card (α := Fin (n + 2))) h1).trans (card_fin _)
        have h3 : Finset.card (α := Fin (n + 2)) Y ≤ r := hc
        omega
      exact ⟨a, fun t ht hta => ha (hta ▸ ht)⟩
    exact (cost_mono this).trans_eq ((cost_num 1).trans (by simp))
  · exact one_le_cost (flag r (hollow n)) (0 : Fin (n + 2))

theorem costAt_hollow_large {r n : ℕ} (h : n + 2 ≤ r) :
    costAt r (hollow n) = (n + 2) / (n + 1) := by
  rw [← cost_hollow]
  refine le_antisymm (cost_mono (flag_red _ _)) (cost_mono ⟨id, ?_⟩)
  rintro (Z : Set (Fin (n + 2))) ⟨_, _, hZ⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 2), a ∉ (Z : Set (Fin (n + 2))) := by
    by_contra hcon; push Not at hcon
    obtain ⟨a, ha⟩ := hZ (univ : Finset (Fin (n + 2))) (fun x _ => hcon x) ⟨(0 : Fin (n + 2)), mem_univ _⟩
      (by change Finset.card (univ : Finset (Fin (n + 2))) ≤ r; rwa [card_fin])
    exact ha a (mem_univ _) rfl
  exact ⟨a, fun s hs hsa => ha (hsa ▸ hs.1)⟩

/-- The invariants `costAt 2, costAt 3, …` are pairwise different. -/
theorem costAt_injective {q r : ℕ} (hq : 2 ≤ q) (h : q < r) : costAt q ≠ costAt r := by
  intro e
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  have := congrFun e (hollow n)
  rw [costAt_hollow_small h, costAt_hollow_large le_rfl, eq_div_iff (by positivity)] at this
  linarith

/-- **Arity hierarchy.** Any supply of `hollow n` yields `hollow m` exactly when `n ≤ m`. -/
theorem hollow_hierarchy (m n : ℕ) : (∃ k, hollow m ≼ pow (hollow n) k) ↔ n ≤ m := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hlt
    have hs := costAt_spectral (r := m + 2) (by omega)
    have := hs.mono hk
    rw [hs.pow, costAt_hollow_small (r := m + 2) (n := n) (by omega),
      costAt_hollow_large (n := m) le_rfl, one_pow,
      div_le_one (by positivity)] at this
    linarith
  · intro h
    refine ⟨1, Red.trans ?_ (one_mul' (hollow n)).2⟩
    have hr : ∀ b : Fin (n + 2), ∃ a : Fin (m + 2),
        (⟨min a.1 (n + 1), by omega⟩ : Fin (n + 2)) = b := fun b =>
      ⟨⟨b.1, by omega⟩, Fin.ext (by simp; omega)⟩
    choose g hg using hr
    refine red_of (I := hollow m) (J := hollow n)
      (fun s => (⟨min s.1 (n + 1), by omega⟩ : Fin (n + 2))) g ?_
    intro s b hs hsg
    exact hs (by rw [hsg]; exact hg b)

/-- A question no two of whose situations conflict, whose repeated price is still `3/2`,
and from which no supply ever extracts one distinguishable pair. -/
theorem triangle : cost (hollow 1) = 3 / 2 ∧ ∀ k, ¬ num 2 ≼ pow (hollow 1) k := by
  refine ⟨by rw [cost_hollow]; norm_num, fun k h => ?_⟩
  have hs := costAt_spectral (r := 2) le_rfl
  have := hs.mono h
  rw [hs.pow, hs.num, costAt_hollow_small (by omega), one_pow] at this
  norm_num at this

/-! ### Instruments whose tests change the situation -/

structure Inst where
  X : Type
  T : Type
  O : Type
  out : X → T → O
  next : X → T → X
inductive Plan (T O A : Type) : Type
  | done : A → Plan T O A
  | ask : T → (O → Plan T O A) → Plan T O A
namespace Plan
def run (M : Inst) {A : Type} : Plan M.T M.O A → M.X → A
  | done a, _ => a
  | ask t k, x => run M (k (M.out x t)) (M.next x t)
def bind {T O A B : Type} : Plan T O A → (A → Plan T O B) → Plan T O B
  | done a, f => f a
  | ask t k, f => ask t fun o => bind (k o) f
def map {T O A B : Type} (f : A → B) (p : Plan T O A) : Plan T O B := p.bind fun a => done (f a)
theorem run_map (M : Inst) {A B : Type} (f : A → B) (p : Plan M.T M.O A) (x : M.X) :
    run M (p.map f) x = f (run M p x) := by
  induction p generalizing x with
  | done a => rfl
  | ask t k ih => exact ih _ _
theorem run_bind_still (M : Inst) (hM : ∀ x t, M.next x t = x) {A B : Type}
    (p : Plan M.T M.O A) (f : A → Plan M.T M.O B) (x : M.X) :
    run M (p.bind f) x = run M (f (run M p x)) x := by
  induction p generalizing x with
  | done a => rfl
  | ask t k ih => simp only [bind, run, hM]; exact ih _ _
end Plan

/-- One run of the instrument answers the requirement about the *initial* situation. -/
def Solves (M : Inst) {A : Type} (ok : M.X → A → Prop) : Prop :=
  ∃ p : Plan M.T M.O A, ∀ x, ok x (p.run M x)

/-- Without disturbance, separately answerable questions are jointly answerable. -/
theorem solves_and_of_still (M : Inst) (hM : ∀ x t, M.next x t = x) {A B : Type}
    {p : M.X → A → Prop} {q : M.X → B → Prop} (hp : Solves M p) (hq : Solves M q) :
    Solves M (fun x (c : A × B) => p x c.1 ∧ q x c.2) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  refine ⟨P.bind fun a => Q.map fun b => (a, b), fun x => ?_⟩
  rw [Plan.run_bind_still M hM, Plan.run_map]
  exact ⟨hP x, hQ x⟩

/-- Two instruments on independent situations, operated in any interleaving. -/
def par (M N : Inst) : Inst where
  X := M.X × N.X
  T := M.T ⊕ N.T
  O := M.O ⊕ N.O
  out x t := match t with
    | .inl t => .inl (M.out x.1 t)
    | .inr t => .inr (N.out x.2 t)
  next x t := match t with
    | .inl t => (M.next x.1 t, x.2)
    | .inr t => (x.1, N.next x.2 t)

/-- Operate `N` in imagination, from a fixed start. -/
def left (M N : Inst) {A : Type} : Plan (par M N).T (par M N).O A → N.X → Plan M.T M.O A
  | .done a, _ => .done a
  | .ask (.inl t) k, y => .ask t fun o => left M N (k (.inl o)) y
  | .ask (.inr t) k, y => left M N (k (.inr (N.out y t))) (N.next y t)
def right (M N : Inst) {A : Type} : Plan (par M N).T (par M N).O A → M.X → Plan N.T N.O A
  | .done a, _ => .done a
  | .ask (.inr t) k, x => .ask t fun o => right M N (k (.inr o)) x
  | .ask (.inl t) k, x => right M N (k (.inl (M.out x t))) (M.next x t)
theorem run_left (M N : Inst) {A : Type} (p : Plan (par M N).T (par M N).O A) (x : M.X) (y : N.X) :
    (left M N p y).run M x = p.run (par M N) (x, y) := by
  induction p generalizing x y with
  | done a => rfl
  | ask t k ih => rcases t with t | t <;> exact ih _ _ _
theorem run_right (M N : Inst) {A : Type} (p : Plan (par M N).T (par M N).O A) (x : M.X) (y : N.X) :
    (right M N p x).run N y = p.run (par M N) (x, y) := by
  induction p generalizing x y with
  | done a => rfl
  | ask t k ih => rcases t with t | t <;> exact ih _ _ _

/-- Operate one part of a pair; `a₀` fills reports that cannot occur. -/
def liftL (M N : Inst) {A : Type} (a₀ : A) : Plan M.T M.O A → Plan (par M N).T (par M N).O A
  | .done a => .done a
  | .ask t k => .ask (.inl t) fun o => match o with
      | .inl o => liftL M N a₀ (k o)
      | .inr _ => .done a₀
def liftR (M N : Inst) {A : Type} (a₀ : A) : Plan N.T N.O A → Plan (par M N).T (par M N).O A
  | .done a => .done a
  | .ask t k => .ask (.inr t) fun o => match o with
      | .inr o => liftR M N a₀ (k o)
      | .inl _ => .done a₀
theorem run_liftR (M N : Inst) {A : Type} (a₀ : A) (p : Plan N.T N.O A) (x : M.X) (y : N.X) :
    (liftR M N a₀ p).run (par M N) (x, y) = p.run N y := by
  induction p generalizing y with
  | done a => rfl
  | ask t k ih => rw [liftR]; exact ih (N.out y t) (N.next y t)
theorem run_liftL_bind (M N : Inst) {A B : Type} (a₀ : A) (p : Plan M.T M.O A)
    (f : A → Plan (par M N).T (par M N).O B) (x : M.X) (y : N.X) :
    ∃ x', ((liftL M N a₀ p).bind f).run (par M N) (x, y) = (f (p.run M x)).run (par M N) (x', y) := by
  induction p generalizing x with
  | done a => exact ⟨x, rfl⟩
  | ask t k ih => rw [liftL]; exact ih (M.out x t) (M.next x t)

/-- **Independent companions neither help nor hinder**, even with interleaving and
disturbance: a joint task is solved exactly when each part is solved alone. -/
theorem solves_par (M N : Inst) [Nonempty M.X] [Nonempty N.X] {A B : Type}
    (p : M.X → A → Prop) (q : N.X → B → Prop) :
    Solves (par M N) (fun x (c : A × B) => p x.1 c.1 ∧ q x.2 c.2) ↔ Solves M p ∧ Solves N q := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨x0⟩ := ‹Nonempty M.X›
    obtain ⟨y0⟩ := ‹Nonempty N.X›
    refine ⟨⟨(left M N P y0).map Prod.fst, fun x => ?_⟩, ⟨(right M N P x0).map Prod.snd, fun y => ?_⟩⟩
    · rw [Plan.run_map, run_left]; exact (hP (x, y0)).1
    · rw [Plan.run_map, run_right]; exact (hP (x0, y)).2
  · rintro ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
    have a₀ : A := P.run M (Classical.arbitrary _)
    have b₀ : B := Q.run N (Classical.arbitrary _)
    refine ⟨(liftL M N a₀ P).bind fun a => (liftR M N b₀ Q).map fun b => (a, b), ?_⟩
    rintro ⟨x, y⟩
    obtain ⟨x', h⟩ := run_liftL_bind M N a₀ P (fun a => (liftR M N b₀ Q).map fun b => (a, b)) x y
    have h' := h.trans (Plan.run_map (par M N) _ _ _)
    rw [run_liftR] at h'
    rw [h']
    exact ⟨hP x, hQ y⟩

/-- Three situations, two tests; either test reports faithfully and then resets to `0`. -/
def probe : Inst where
  X := Fin 3
  T := Bool
  O := Bool
  out (x : Fin 3) t := decide (x = if t then 1 else 2)
  next _ _ := (0 : Fin 3)
theorem probe_solves (t : Bool) :
    Solves probe (fun (x : Fin 3) (b : Bool) => b = decide (x = if t then (1 : Fin 3) else 2)) :=
  ⟨.ask t .done, fun _ => rfl⟩
theorem probe_not_both : ¬ Solves probe (fun (x : Fin 3) (c : Bool × Bool) =>
    c.1 = decide (x = (1 : Fin 3)) ∧ c.2 = decide (x = (2 : Fin 3))) := by
  rintro ⟨p, hp⟩
  cases p with
  | done c =>
    have h1 := (hp (1 : Fin 3)).1; have h0 := (hp (0 : Fin 3)).1
    exact absurd (h1.symm.trans h0) (by decide)
  | ask t k =>
    cases t
    · have h1 := (hp (1 : Fin 3)).1; have h0 := (hp (0 : Fin 3)).1
      exact absurd (h1.symm.trans h0) (by decide)
    · have h1 := (hp (2 : Fin 3)).2; have h0 := (hp (0 : Fin 3)).2
      exact absurd (h1.symm.trans h0) (by decide)
/-- Two copies of the situation repair the loss. -/
theorem probe_two_copies : ∃ p : Plan (par probe probe).T (par probe probe).O (Bool × Bool),
    ∀ x : Fin 3, p.run (par probe probe) (x, x) = (decide (x = 1), decide (x = 2)) := by
  obtain ⟨p, hp⟩ := (@solves_par probe probe ⟨(0 : Fin 3)⟩ ⟨(0 : Fin 3)⟩ Bool Bool _ _).2
    ⟨probe_solves true, probe_solves false⟩
  exact ⟨p, fun x => Prod.ext (hp (x, x)).1 (hp (x, x)).2⟩

/-- **No single question stands for a disturbing instrument**: nothing it solves decodes
to everything it solves. -/
theorem probe_no_strongest : ¬ ∃ (C : Type) (q : probe.X → C → Prop), Solves probe q ∧
    ∀ (r : probe.X → Bool → Prop), Solves probe r →
      ∃ g : C → Bool, ∀ x c, q x c → r x (g c) := by
  rintro ⟨C, q, ⟨p, hp⟩, h⟩
  obtain ⟨g, hg⟩ := h _ (probe_solves true)
  obtain ⟨g', hg'⟩ := h _ (probe_solves false)
  refine probe_not_both ⟨p.map fun c => (g c, g' c), fun x => ?_⟩
  rw [Plan.run_map]
  exact ⟨hg x _ (hp x), hg' x _ (hp x)⟩

end Inq

#print axioms Inq.add_mul'
#print axioms Inq.num_red
#print axioms Inq.cost_spectral
#print axioms Inq.rank_limit
#print axioms Inq.cost_greatest
#print axioms Inq.costAt_spectral
#print axioms Inq.costAt_one_fails
#print axioms Inq.costAt_injective
#print axioms Inq.hollow_hierarchy
#print axioms Inq.triangle
#print axioms Inq.solves_and_of_still
#print axioms Inq.solves_par
#print axioms Inq.probe_two_copies
#print axioms Inq.probe_no_strongest
