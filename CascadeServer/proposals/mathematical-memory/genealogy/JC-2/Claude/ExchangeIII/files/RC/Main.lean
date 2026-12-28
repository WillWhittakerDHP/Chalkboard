import Mathlib
open Classical
namespace RC
universe u
/-- A device: the known table. -/
structure Device (S A O : Type*) where
  read : A → S → O
  move : A → S → S

variable {S A O I Q : Type*} (D : Device S A O)

/-- State after a word. -/
def run : List A → S → S
  | [], s => s
  | a :: w, s => run w (D.move a s)
/-- Readings shown by a word. -/
def tr : List A → S → List O
  | [], _ => []
  | a :: w, s => D.read a s :: tr w (D.move a s)

theorem run_append (u v : List A) (s : S) : run D (u ++ v) s = run D v (run D u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih _
theorem tr_append (u v : List A) (s : S) : tr D (u ++ v) s = tr D u s ++ tr D v (run D u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [tr, run, ih]
theorem tr_length (u : List A) (s : S) : (tr D u s).length = u.length := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [tr, ih]
theorem tr_append_iff (u v : List A) (s t : S) : tr D (u ++ v) s = tr D (u ++ v) t ↔
    tr D u s = tr D u t ∧ tr D v (run D u s) = tr D v (run D u t) := by
  rw [tr_append, tr_append]
  exact ⟨fun h => List.append_inj h (by simp [tr_length]), fun h => by rw [h.1, h.2]⟩

/-- The candidates still possible after word `u` if the truth is `x`.  A situation is a finite set `C`
of candidates together with the state `f x` the device is in now if the truth is `x`. -/
noncomputable def cell (C : Finset I) (f : I → S) (u : List A) (x : I) : Finset I :=
  C.filter fun y => tr D u (f y) = tr D u (f x)

/-- `Forces G C f`: some adaptive strategy, from situation `(C,f)`, surely ends in a situation in `G`. -/
inductive Forces (G : Finset I → (I → S) → Prop) : Finset I → (I → S) → Prop
  | done {C f} : G C f → Forces G C f
  | act {C f} (a : A) : (∀ x ∈ C, Forces G (cell D C f [a] x) (fun y => D.move a (f y))) → Forces G C f

variable {D}
theorem mem_cell {C : Finset I} {f : I → S} {u : List A} {x y : I} :
    y ∈ cell D C f u x ↔ y ∈ C ∧ tr D u (f y) = tr D u (f x) := by simp [cell]
theorem cell_append (C : Finset I) (f : I → S) (u v : List A) (x : I) :
    cell D (cell D C f u x) (fun y => run D u (f y)) v x = cell D C f (u ++ v) x := by
  ext y; simp only [mem_cell, tr_append_iff, and_assoc]
theorem cell_nil (C : Finset I) (f : I → S) (x : I) : cell D C f [] x = C := by
  ext y; simp [mem_cell, tr]

/-- Goals that extra knowledge cannot spoil and that only concern the real candidates. -/
def Hereditary (G : Finset I → (I → S) → Prop) : Prop :=
  ∀ C f C' f', G C f → C' ⊆ C → (∀ x ∈ C', f' x = f x) → G C' f'

theorem Forces.mono {G : Finset I → (I → S) → Prop} (hG : Hereditary G) {C f} (h : Forces D G C f) :
    ∀ C' f', C' ⊆ C → (∀ x ∈ C', f' x = f x) → Forces D G C' f' := by
  induction h with
  | done h => intro C' f' h1 h2; exact .done (hG _ _ _ _ h h1 h2)
  | act a _ ih =>
    intro C' f' h1 h2
    refine .act a fun x hx => ih x (h1 hx) _ _ ?_ ?_
    · intro y hy
      rw [mem_cell] at hy ⊢
      rw [← h2 x hx, ← h2 y hy.1]; exact ⟨h1 hy.1, hy.2⟩
    · intro y hy; rw [mem_cell] at hy; simp only; rw [h2 y hy.1]

theorem Forces.bind {G H : Finset I → (I → S) → Prop} {C f} (h : Forces D G C f)
    (k : ∀ C' f', C' ⊆ C → G C' f' → Forces D H C' f') : Forces D H C f := by
  induction h with
  | done h => exact k _ _ (Finset.Subset.refl _) h
  | act a _ ih =>
    exact .act a fun x hx => ih x hx fun C' f' hs hg =>
      k C' f' (hs.trans (Finset.filter_subset _ _)) hg

/-- Running a fixed word is a strategy. -/
theorem Forces.word {G : Finset I → (I → S) → Prop} (w : List A) :
    ∀ {C : Finset I} {f : I → S}, C.Nonempty →
    (∀ x ∈ C, Forces D G (cell D C f w x) (fun y => run D w (f y))) → Forces D G C f := by
  induction w with
  | nil =>
    rintro C f ⟨x, hx⟩ h
    have := h x hx; rwa [cell_nil] at this
  | cons a w ih =>
    intro C f _ h
    refine .act a fun x hx => ih ⟨x, mem_cell.2 ⟨hx, rfl⟩⟩ fun y hy => ?_
    have hy' := mem_cell.1 hy
    have := h y hy'.1
    have e : cell D C f [a] x = cell D C f [a] y := by
      ext z; simp only [mem_cell]; rw [hy'.2]
    rw [e]
    exact (cell_append C f [a] w y).symm ▸ this

/-- Following a winning strategy when the truth is `x` performs some word and ends in the goal. -/
theorem Forces.play {G : Finset I → (I → S) → Prop} {C f} (h : Forces D G C f) :
    ∀ x ∈ C, ∃ w, G (cell D C f w x) (fun y => run D w (f y)) := by
  induction h with
  | done h => intro x _; exact ⟨[], by rw [cell_nil]; exact h⟩
  | @act C f a _ ih =>
    intro x hx
    obtain ⟨w, hw⟩ := ih x hx x (mem_cell.2 ⟨hx, rfl⟩)
    refine ⟨a :: w, ?_⟩
    have := cell_append (D := D) C f [a] w x
    simp only [run] at this
    rw [this] at hw; exact hw

/-! ## Nothing is ever lost -/

/-- Be back where `f₀` says, for every remaining candidate (having perhaps excluded some). -/
def Returned (f₀ : I → S) (C : Finset I) (f : I → S) : Prop := ∀ x ∈ C, f x = f₀ x
/-- The question `q` about the candidates is answered. -/
def Settles (q : I → Q) (C : Finset I) (_ : I → S) : Prop := ∀ x ∈ C, ∀ y ∈ C, q x = q y

theorem returned_her (f₀ : I → S) : Hereditary (Returned f₀) := fun _ _ _ _ h hs he x hx =>
  (he x hx).trans (h x (hs hx))
theorem settles_her (q : I → Q) : Hereditary (S := S) (Settles q) := fun _ _ _ _ h hs _ x hx y hy =>
  h x (hs hx) y (hs hy)

variable (D) in
/-- No operation takes two states with the same reading to one state (a condition on pairs). -/
def NoMerge : Prop := ∀ a s t, D.read a s = D.read a t → D.move a s = D.move a t → s = t
variable (D) in
/-- Each move of each single, known state can be undone (a condition on single states). -/
def Undoable : Prop := ∀ a s, ∃ w, run D w (D.move a s) = s

theorem NoMerge.word (h : NoMerge D) (w : List A) : ∀ {s t}, tr D w s = tr D w t →
    run D w s = run D w t → s = t := by
  induction w with
  | nil => intro s t _ h2; exact h2
  | cons a w ih =>
    intro s t h1 h2
    simp only [tr, List.cons.injEq] at h1
    exact h a s t h1.1 (ih h1.2 h2)

theorem Undoable.word (h : Undoable D) (u : List A) : ∀ s, ∃ w, run D w (run D u s) = s := by
  induction u with
  | nil => intro s; exact ⟨[], rfl⟩
  | cons a u ih =>
    intro s
    obtain ⟨w, hw⟩ := ih (D.move a s)
    obtain ⟨v, hv⟩ := h a s
    exact ⟨w ++ v, by rw [run_append]; simp only [run]; rw [hw, hv]⟩

/-- `w` repeated `k` times. -/
def rep (w : List A) : ℕ → List A
  | 0 => []
  | k + 1 => w ++ rep w k
theorem run_rep (w : List A) (k : ℕ) (s : S) : run D (rep w k) s = (run D w)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [rep, run_append, ih, Function.iterate_succ_apply]

theorem idem [Finite S] (T : S → S) : ∃ k, ∀ s, T^[k+1] (T^[k+1] s) = T^[k+1] s := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => T^[n])
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  replace hab : T^[a] = T^[a + p + 1] := hab
  have h1 : ∀ j, T^[a + j + (p+1)] = T^[a + j] := fun j => by
    rw [show a + j + (p+1) = j + (a + p + 1) by ring, Function.iterate_add, ← hab,
      ← Function.iterate_add, add_comm]
  have h2 : ∀ n j, T^[a + j + n * (p+1)] = T^[a + j] := fun n => by
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [show a + j + (n+1)*(p+1) = a + (j + n*(p+1)) + (p+1) by ring, h1, ← add_assoc, ih]
  refine ⟨(a+1)*(p+1) - 1, fun s => ?_⟩
  have e : (a+1)*(p+1) - 1 + 1 = (a+1)*(p+1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have e2 : (a+1)*(p+1) = a + (a*p + p + 1) := by ring
  rw [e, ← Function.iterate_add_apply]
  have := h2 (a+1) (a*p+p+1)
  rw [← e2] at this
  rw [this]

/-- RETURN THEOREM.  If no operation merges two states with the same reading and each single move can be
undone, then after any play from any situation an adaptive strategy puts the device back, simultaneously
for all remaining candidates, without knowing which is the true one. -/
theorem return_theorem [Finite S] (hM : NoMerge D) (hU : Undoable D) (n : ℕ) :
    ∀ (C : Finset I) (f : I → S) (u : List A), C.card ≤ n →
      (∀ x ∈ C, ∀ y ∈ C, tr D u (f x) = tr D u (f y)) →
      Forces D (Returned f) C (fun y => run D u (f y)) := by
  induction n with
  | zero =>
    intro C f u hc _
    have : C = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this; exact .done fun x hx => absurd hx (Finset.notMem_empty x)
  | succ n ih =>
    intro C f u hc htr
    rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact .done fun x hx => absurd hx (Finset.notMem_empty x)
    obtain ⟨w, hw⟩ := hU.word u (f x)
    obtain ⟨k, hk⟩ := idem (run D (u ++ w))
    set V := rep (u ++ w) (k+1) with hV
    have hVx : run D V (f x) = f x := by
      rw [hV, run_rep]
      exact Function.iterate_fixed (by rw [run_append]; exact hw) _
    -- the word performed: the rest of `V`, then `V`
    set L := w ++ rep (u ++ w) k ++ V with hL
    have hLV : u ++ L = V ++ V := by simp [hL, hV, rep]
    refine Forces.word L ⟨x, hx⟩ fun z hz => ?_
    set C' := cell D C (fun y => run D u (f y)) L z with hC'
    have hsub : C' ⊆ C := Finset.filter_subset _ _
    have htr' : ∀ y ∈ C', ∀ y' ∈ C', tr D (u ++ L) (f y) = tr D (u ++ L) (f y') := by
      intro y hy y' hy'
      have h1 := mem_cell.1 hy; have h2 := mem_cell.1 hy'
      exact (tr_append_iff D u L _ _).2 ⟨htr _ h1.1 _ h2.1, h1.2.trans h2.2.symm⟩
    by_cases hxC : x ∈ C'
    · refine .done fun y hy => ?_
      have h := htr' y hy x hxC
      change run D L (run D u (f y)) = f y
      rw [← run_append, hLV, run_append]
      rw [hLV, tr_append_iff, hVx] at h
      have h3 : tr D V (run D V (f y)) = tr D V (f y) := h.2.trans h.1.symm
      have h4 : run D V (run D V (f y)) = run D V (f y) := by
        simp only [hV, run_rep]; exact hk _
      rw [h4]; exact hM.word V h3 h4
    · have hlt : C'.card < C.card :=
        Finset.card_lt_card ⟨hsub, fun h => hxC (h hx)⟩
      have := ih C' f (u ++ L) (by omega) htr'
      simpa only [run_append] using this

variable (D) in
/-- No operation is ever regrettable: whatever goal could be forced before it can be forced after it. -/
def NothingLost : Prop := ∀ (C : Finset S) (f : S → S) (G : Finset S → (S → S) → Prop),
  Hereditary G → Forces D G C f →
    ∀ a, ∀ x ∈ C, Forces D G (cell D C f [a] x) (fun y => D.move a (f y))

variable (D) in
/-- The same after a whole play. -/
def NothingLostEver : Prop := ∀ (C : Finset S) (f : S → S) (G : Finset S → (S → S) → Prop),
  Hereditary G → Forces D G C f →
    ∀ u, ∀ x ∈ C, Forces D G (cell D C f u x) (fun y => run D u (f y))

/-- MAIN THEOREM. -/
theorem nothing_lost_tfae [Finite S] :
    List.TFAE [NothingLost D, NothingLostEver D, NoMerge D ∧ Undoable D] := by
  tfae_have 3 → 2 := by
    rintro ⟨hM, hU⟩ C f G hG h u x hx
    have hr := return_theorem hM hU _ (cell D C f u x) f u le_rfl (by
      intro y hy z hz; exact (mem_cell.1 hy).2.trans (mem_cell.1 hz).2.symm)
    exact hr.bind fun C' f' hs hr' => h.mono hG _ _ (hs.trans (Finset.filter_subset _ _)) hr'
  tfae_have 2 → 1 := fun h C f G hG hF a x hx => h C f G hG hF [a] x hx
  tfae_have 1 → 3 := by
    intro h
    refine ⟨fun a s t hr hm => ?_, fun a s => ?_⟩
    · have := h {s, t} id _ (returned_her id) (.done fun _ _ => rfl) a s (by simp)
      have ht : t ∈ cell D {s, t} id [a] s := mem_cell.2 ⟨by simp, by simp [tr, hr]⟩
      have hs : s ∈ cell D {s, t} id [a] s := mem_cell.2 ⟨by simp, rfl⟩
      obtain ⟨w, hw⟩ := this.play s hs
      have h1 := hw s (mem_cell.2 ⟨hs, rfl⟩)
      have h2 := hw t (mem_cell.2 ⟨ht, by simp [hm]⟩)
      simp only [id] at h1 h2
      rw [← h1, ← h2, hm]
    · have := h {s} id _ (returned_her id) (.done fun _ _ => rfl) a s (by simp)
      obtain ⟨w, hw⟩ := this.play s (mem_cell.2 ⟨by simp, rfl⟩)
      exact ⟨w, hw s (mem_cell.2 ⟨mem_cell.2 ⟨by simp, rfl⟩, rfl⟩)⟩
  tfae_finish

/-! ## Knowledge alone -/
variable (D) in
/-- No word tells `s` from `t`. -/
def Indist (s t : S) : Prop := ∀ w, tr D w s = tr D w t

/-- Local knowledge theorem: a question stays answerable after every play from `(C,f)` iff this
holds for each two candidates with different answers. -/
theorem knowledge_pairwise (q : I → Q) (C : Finset I) (f : I → S) :
    (∀ u, ∀ x ∈ C, Forces D (Settles q) (cell D C f u x) (fun y => run D u (f y))) ↔
    (∀ x ∈ C, ∀ y ∈ C, q x ≠ q y → ∀ u, tr D u (f x) = tr D u (f y) →
      ¬ Indist D (run D u (f x)) (run D u (f y))) := by
  constructor
  · intro h x hx y hy hq u hu hI
    have hx' : x ∈ cell D C f u x := mem_cell.2 ⟨hx, rfl⟩
    obtain ⟨w, hw⟩ := (h u x hx).play x hx'
    exact hq (hw x (mem_cell.2 ⟨hx', rfl⟩) y
      (mem_cell.2 ⟨mem_cell.2 ⟨hy, hu.symm⟩, (hI w).symm⟩))
  · intro h
    suffices key : ∀ n, ∀ C' ⊆ C, C'.card ≤ n → ∀ u, (∀ x ∈ C', ∀ y ∈ C', tr D u (f x) = tr D u (f y)) →
        Forces D (Settles q) C' (fun y => run D u (f y)) from
      fun u x _ => key _ _ (Finset.filter_subset _ _) le_rfl u fun y hy z hz =>
        (mem_cell.1 hy).2.trans (mem_cell.1 hz).2.symm
    intro n
    induction n with
    | zero =>
      intro C' _ hc u _
      have : C' = ∅ := Finset.card_eq_zero.1 (by omega)
      subst this; exact .done fun x hx => absurd hx (Finset.notMem_empty x)
    | succ n ih =>
      intro C' hs hc u hu
      by_cases hq : Settles q C' (fun y => run D u (f y))
      · exact .done hq
      simp only [Settles, not_forall] at hq
      obtain ⟨x, hx, y, hy, hxy⟩ := hq
      have := h x (hs hx) y (hs hy) hxy u (hu x hx y hy)
      simp only [Indist, not_forall] at this
      obtain ⟨w, hw⟩ := this
      refine Forces.word w ⟨x, hx⟩ fun z hz => ?_
      set K := cell D C' (fun y => run D u (f y)) w z
      have hK : K ⊆ C' := Finset.filter_subset _ _
      have hlt : K.card < C'.card := by
        refine Finset.card_lt_card ⟨hK, fun hh => hw ?_⟩
        exact (mem_cell.1 (hh hx)).2.trans (mem_cell.1 (hh hy)).2.symm
      have := ih K (hK.trans hs) (by omega) (u ++ w) fun a ha b hb =>
        (tr_append_iff D u w _ _).2 ⟨hu _ (hK ha) _ (hK hb),
          (mem_cell.1 ha).2.trans (mem_cell.1 hb).2.symm⟩
      simpa only [run_append] using this

variable (D) in
/-- No operation destroys an answerable question about the candidates. -/
def NoQuestionLost : Prop := ∀ (C : Finset S) (f : S → S) (q : S → Prop),
  Forces D (Settles q) C f → ∀ a, ∀ x ∈ C,
    Forces D (Settles q) (cell D C f [a] x) (fun y => D.move a (f y))
variable (D) in
/-- `NoMerge` up to indistinguishability. -/
def NoMergeMod : Prop := ∀ a s t, D.read a s = D.read a t → Indist D (D.move a s) (D.move a t) → Indist D s t

theorem NoMergeMod.word (h : NoMergeMod D) (w : List A) : ∀ {s t}, tr D w s = tr D w t →
    Indist D (run D w s) (run D w t) → Indist D s t := by
  induction w with
  | nil => intro s t _ h2; exact h2
  | cons a w ih =>
    intro s t h1 h2
    simp only [tr, List.cons.injEq] at h1
    exact h a s t h1.1 (ih h1.2 h2)

/-- Under `NoMergeMod`, after any play, everything any experiment on pairs could tell is still
learnable by one strategy. -/
theorem identify (h : NoMergeMod D) (q : I → Q) (C : Finset I) (f : I → S)
    (hq : ∀ x ∈ C, ∀ y ∈ C, Indist D (f x) (f y) → q x = q y) (u : List A) (x : I) (hx : x ∈ C) :
    Forces D (Settles q) (cell D C f u x) (fun y => run D u (f y)) :=
  (knowledge_pairwise q C f).2 (fun x hx y hy hne u hu hI => hne (hq x hx y hy (h.word u hu hI))) u x hx

theorem no_question_lost_iff : NoQuestionLost D ↔ NoMergeMod D := by
  constructor
  · intro h a s t hr hI
    by_contra hst
    have hne : s ≠ t := by rintro rfl; exact hst fun _ => rfl
    simp only [Indist, not_forall] at hst
    obtain ⟨w, hw⟩ := hst
    have hF : Forces D (Settles fun x => x = s) {s, t} id := by
      refine Forces.word w ⟨s, by simp⟩ fun z _ => .done fun x hx y hy => ?_
      have h1 := mem_cell.1 hx; have h2 := mem_cell.1 hy
      have h3 := h1.2.trans h2.2.symm
      simp only [Finset.mem_insert, Finset.mem_singleton, id] at h1 h2 h3
      rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl
      · rfl
      · exact absurd h3 hw
      · exact absurd h3.symm hw
      · rfl
    have hs : s ∈ cell D {s, t} id [a] s := mem_cell.2 ⟨by simp, rfl⟩
    have ht : t ∈ cell D {s, t} id [a] s := mem_cell.2 ⟨by simp, by simp [tr, hr]⟩
    obtain ⟨v, hv⟩ := (h _ _ _ hF a s (by simp)).play s hs
    have := hv s (mem_cell.2 ⟨hs, rfl⟩) t (mem_cell.2 ⟨ht, (hI v).symm⟩)
    exact hne (this.mp rfl).symm
  · intro h C f q hF a x hx
    refine identify h q C f (fun y hy z hz hI => ?_) [a] x hx
    obtain ⟨w, hw⟩ := hF.play y hy
    exact hw y (mem_cell.2 ⟨hy, rfl⟩) z (mem_cell.2 ⟨hz, (hI w).symm⟩)

/-! ## In any device: what is free is jointly free -/

/-- If each two candidates with different answers can be separated at no cost (ending with everybody
back in place), then the whole question can be answered at no cost. -/
theorem free_pairwise (q : I → Q) (n : ℕ) : ∀ (C : Finset I) (f f₀ : I → S), C.card ≤ n →
    Returned f₀ C f →
    (∀ x ∈ C, ∀ y ∈ C, q x ≠ q y →
      Forces D (fun C' f' => Returned f₀ C' f' ∧ ¬ (x ∈ C' ∧ y ∈ C')) C f) →
    Forces D (fun C' f' => Returned f₀ C' f' ∧ Settles q C' f') C f := by
  induction n with
  | zero =>
    intro C f f₀ hc hr _
    have : C = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this; exact .done ⟨hr, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | succ n ih =>
    intro C f f₀ hc hr h
    by_cases hq : Settles q C f
    · exact .done ⟨hr, hq⟩
    simp only [Settles, not_forall] at hq
    obtain ⟨x, hx, y, hy, hxy⟩ := hq
    refine (h x hx y hy hxy).bind fun C' f' hs hg => ?_
    have hlt : C'.card < C.card :=
      Finset.card_lt_card ⟨hs, fun hh => hg.2 ⟨hh hx, hh hy⟩⟩
    refine ih C' f' f₀ (by omega) hg.1 fun a ha b hb hab => ?_
    refine (h a (hs ha) b (hs hb) hab).mono ?_ C' f' hs fun z hz => (hg.1 z hz).trans (hr z (hs hz)).symm
    exact fun K g K' g' hK hsK hgK =>
      ⟨returned_her f₀ _ _ _ _ hK.1 hsK hgK, fun hh => hK.2 ⟨hsK hh.1, hsK hh.2⟩⟩

/-! ## Control safety of a particular set of candidates has no finite arity -/
variable (D) in
/-- Every play from the candidates `C` can be undone. -/
def SafeSet (C : Finset S) : Prop :=
  ∀ u, ∀ x ∈ C, Forces D (Returned id) (cell D C id u x) (run D u)

/-- `k` two-state counters; operation `i` sets counter `i` to true, the others to false.  Blind. -/
def lamps (k : ℕ) : Device (Fin k × Bool) (Fin k) Unit where
  read _ _ := ()
  move i s := (s.1, decide (s.1 = i))
/-- All counters at false. -/
def allOff (k : ℕ) : Finset (Fin k × Bool) := Finset.univ.filter fun s => s.2 = false

theorem lamps_fst (k : ℕ) (u : List (Fin k)) : ∀ s, (run (lamps k) u s).1 = s.1 := by
  induction u with
  | nil => intro s; rfl
  | cons a u ih => intro s; exact ih _
theorem lamps_tr (k : ℕ) (u : List (Fin k)) : ∀ s t, tr (lamps k) u s = tr (lamps k) u t := by
  induction u with
  | nil => intro s t; rfl
  | cons a u ih => intro s t; simp only [tr]; rw [ih _ ((lamps k).move a t)]

theorem lamps_proper_safe (k : ℕ) (C : Finset (Fin k × Bool)) (hC : C ⊂ allOff k) :
    SafeSet (lamps k) C := by
  intro u x hx
  obtain ⟨hs, hn⟩ := hC
  obtain ⟨⟨i, b⟩, hi, hiC⟩ := Finset.not_subset.1 hn
  refine .act i fun z hz => .done fun y hy => ?_
  have hyC : y ∈ C := (mem_cell.1 (mem_cell.1 hy).1).1
  have hb : b = false := (Finset.mem_filter.1 hi).2
  have hy2 : y.2 = false := (Finset.mem_filter.1 (hs hyC)).2
  have hne : y.1 ≠ i := by rintro rfl; exact hiC (by rw [hb, ← hy2]; exact hyC)
  refine Prod.ext (lamps_fst k u y) ?_
  change decide ((run (lamps k) u y).1 = i) = y.2
  rw [lamps_fst, hy2]; exact decide_eq_false hne

theorem lamps_all_unsafe (k : ℕ) (hk : 0 < k) : ¬ SafeSet (lamps k) (allOff k) := by
  intro h
  have key : ∀ w : List (Fin k), ∀ a, ∃ j, (run (lamps k) (a :: w) (j, false)).2 = true := by
    intro w a
    induction w using List.reverseRecOn with
    | nil => exact ⟨a, by simp [run, lamps]⟩
    | append_singleton w b _ =>
      refine ⟨b, ?_⟩
      rw [← List.cons_append, run_append]
      change decide ((run (lamps k) (a :: w) (b, false)).1 = b) = true
      rw [lamps_fst]; simp
  have hm : ∀ j : Fin k, (j, false) ∈ allOff k := fun j => by simp [allOff]
  have hx := hm ⟨0, hk⟩
  obtain ⟨w, hw⟩ := (h [⟨0, hk⟩] _ hx).play _ (mem_cell.2 ⟨hx, rfl⟩)
  obtain ⟨j, hj⟩ := key w ⟨0, hk⟩
  have := hw (j, false) (mem_cell.2 ⟨mem_cell.2 ⟨hm j, lamps_tr k _ _ _⟩, lamps_tr k _ _ _⟩)
  have h2 := congrArg Prod.snd this
  change (run (lamps k) (⟨0, hk⟩ :: w) (j, false)).2 = false at h2
  rw [hj] at h2; exact absurd h2 (by simp)

/-- For every `k` there is a device and a set of `k+1` candidates, unsafe, all of whose proper subsets
are safe. -/
theorem control_no_finite_arity (k : ℕ) : ∃ (S A : Type) (_ : Finite S) (D : Device S A Unit)
    (B : Finset S), B.card = k + 1 ∧ ¬ SafeSet D B ∧ ∀ C ⊂ B, SafeSet D C := by
  refine ⟨_, _, inferInstance, lamps (k+1), allOff (k+1), ?_, lamps_all_unsafe _ (by omega),
    lamps_proper_safe _⟩
  have : allOff (k+1) = Finset.univ.map ⟨fun j : Fin (k+1) => (j, false), fun a b h => by simpa using h⟩ := by
    ext ⟨j, b⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hb : b = false := (Finset.mem_filter.1 h).2
      subst hb; exact Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩
    · obtain ⟨_, _, h⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg Prod.snd h).symm⟩
  rw [this]; simp

/-! ## The hypothesis cannot be dropped: pairwise distinguishable, never identifiable -/
/-- Operation `b` asks "is it `0`?" / "is it `2`?" and resets to `0`. -/
def shy : Device (Fin 3) Bool Bool where
  read b s := if b then decide (s = 0) else decide (s = 2)
  move _ _ := 0

theorem shy_pairs : ∀ s t, Indist shy s t → s = t := by
  intro s t h
  have h1 := h [true]; have h2 := h [false]
  simp only [tr, shy, List.cons.injEq, and_true, ite_true, decide_eq_decide] at h1 h2
  simp only [Bool.false_eq_true, ite_false, decide_eq_decide] at h2
  omega
theorem shy_const (w : List Bool) : ∀ s t : Fin 3, ∀ b, shy.read b s = shy.read b t →
    tr shy (b :: w) s = tr shy (b :: w) t := by
  intro s t b h; simp only [tr, h]; rfl
theorem shy_not : ¬ Forces shy (Settles (id : Fin 3 → Fin 3)) Finset.univ id := by
  intro h
  -- whichever operation comes first, two states stay together for ever
  have key : ∀ x y : Fin 3, ∀ w, x ≠ y → tr shy w x = tr shy w y →
      ¬ Settles (id : Fin 3 → Fin 3) (cell shy Finset.univ id w x) (fun y => run shy w (id y)) :=
    fun x y w hne ht hs => hne (hs x (mem_cell.2 ⟨by simp, rfl⟩) y (mem_cell.2 ⟨by simp, ht.symm⟩))
  cases h with
  | done h => exact absurd (h 0 (by simp) 1 (by simp)) (by decide)
  | act a h =>
    cases a with
    | true =>
      obtain ⟨w, hw⟩ := (h 1 (by simp)).play 1 (mem_cell.2 ⟨by simp, rfl⟩)
      have e := cell_append (D := shy) Finset.univ (id : Fin 3 → Fin 3) [true] w 1
      simp only [run] at e
      rw [e] at hw
      exact key 1 2 (true :: w) (by decide) (shy_const w 1 2 true (by decide)) hw
    | false =>
      obtain ⟨w, hw⟩ := (h 1 (by simp)).play 1 (mem_cell.2 ⟨by simp, rfl⟩)
      have e := cell_append (D := shy) Finset.univ (id : Fin 3 → Fin 3) [false] w 1
      simp only [run] at e
      rw [e] at hw
      exact key 1 0 (false :: w) (by decide) (shy_const w 1 0 false (by decide)) hw

/-- Measurement without trace: in a device of the main theorem, from any situation one strategy learns
everything any experiment on pairs could tell, and ends with the device where it started. -/
theorem learn_all_and_return [Finite S] (hM : NoMerge D) (hU : Undoable D) (q : I → Q) (C : Finset I)
    (f : I → S) (hq : ∀ x ∈ C, ∀ y ∈ C, Indist D (f x) (f y) → q x = q y) :
    Forces D (fun C' f' => Returned f C' f' ∧ Settles q C' f') C f := by
  refine free_pairwise q _ C f f le_rfl (fun _ _ => rfl) fun x hx y hy hne => ?_
  have : ¬ Indist D (f x) (f y) := fun h => hne (hq x hx y hy h)
  simp only [Indist, not_forall] at this
  obtain ⟨w, hw⟩ := this
  refine Forces.word w ⟨x, hx⟩ fun z _ => ?_
  refine (return_theorem hM hU _ (cell D C f w z) f w le_rfl fun a ha b hb =>
    (mem_cell.1 ha).2.trans (mem_cell.1 hb).2.symm).bind fun C' f' hs hr => .done ⟨hr, fun h => hw ?_⟩
  exact (mem_cell.1 (hs h.1)).2.trans (mem_cell.1 (hs h.2)).2.symm

/-- Blind wheels with `n i` positions; the only operation turns every wheel one step. -/
def wheels {k : ℕ} (n : Fin k → ℕ) : Device (Σ i, ZMod (n i)) Unit Unit where
  read _ _ := ()
  move _ s := ⟨s.1, s.2 + 1⟩

theorem wheels_run {k : ℕ} (n : Fin k → ℕ) : ∀ (w : List Unit) i (z : ZMod (n i)),
    run (wheels n) w ⟨i, z⟩ = ⟨i, z + (w.length : ZMod (n i))⟩ := by
  intro w
  induction w with
  | nil => intro i z; simp [run]
  | cons a w ih =>
    intro i z
    change run (wheels n) w ⟨i, z + 1⟩ = _
    rw [ih]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; congr 1; ring

theorem wheels_noMerge {k : ℕ} (n : Fin k → ℕ) : NoMerge (wheels n) := by
  rintro _ ⟨i, z⟩ ⟨j, z'⟩ _ h
  simp only [wheels, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [add_right_cancel (eq_of_heq h)]
/-- A single known state is back within `n i - 1` steps. -/
theorem wheels_undoable {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) :
    ∀ a s, ∃ w, w.length = n s.1 - 1 ∧ run (wheels n) w ((wheels n).move a s) = s := by
  rintro a ⟨i, z⟩
  refine ⟨List.replicate (n i - 1) (), by simp, ?_⟩
  change run (wheels n) _ ⟨i, z + 1⟩ = _
  rw [wheels_run, List.length_replicate, Nat.cast_sub (hn i)]; simp

/-! ## Costs: knowing is cheap, undoing is not -/
/-- As `Forces`, within `n` operations. -/
inductive ForcesIn (D : Device S A O) (G : Finset I → (I → S) → Prop) : ℕ → Finset I → (I → S) → Prop
  | done {n C f} : G C f → ForcesIn D G n C f
  | act {n C f} (a : A) : (∀ x ∈ C, ForcesIn D G n (cell D C f [a] x) (fun y => D.move a (f y))) →
      ForcesIn D G (n+1) C f

theorem ForcesIn.le {G : Finset I → (I → S) → Prop} {n C f} (h : ForcesIn D G n C f) :
    ∀ m, n ≤ m → ForcesIn D G m C f := by
  induction h with
  | done h => intro m _; exact .done h
  | act a _ ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .act a fun x hx => ih x hx m (by omega)

theorem ForcesIn.word {G : Finset I → (I → S) → Prop} {n : ℕ} (w : List A) :
    ∀ {C : Finset I} {f : I → S}, C.Nonempty →
    (∀ x ∈ C, ForcesIn D G n (cell D C f w x) (fun y => run D w (f y))) →
      ForcesIn D G (n + w.length) C f := by
  induction w with
  | nil =>
    rintro C f ⟨x, hx⟩ h
    have := h x hx; rwa [cell_nil] at this
  | cons a w ih =>
    intro C f _ h
    refine .act a fun x hx => ih ⟨x, mem_cell.2 ⟨hx, rfl⟩⟩ fun y hy => ?_
    have hy' := mem_cell.1 hy
    have := h y hy'.1
    have e : cell D C f [a] x = cell D C f [a] y := by
      ext z; simp only [mem_cell]; rw [hy'.2]
    rw [e]
    exact (cell_append C f [a] w y).symm ▸ this

theorem ForcesIn.play {G : Finset I → (I → S) → Prop} {n C f} (h : ForcesIn D G n C f) :
    ∀ x ∈ C, ∃ w, w.length ≤ n ∧ G (cell D C f w x) (fun y => run D w (f y)) := by
  induction h with
  | done h => intro x _; exact ⟨[], by simp, by rw [cell_nil]; exact h⟩
  | @act n C f a _ ih =>
    intro x hx
    obtain ⟨w, hl, hw⟩ := ih x hx x (mem_cell.2 ⟨hx, rfl⟩)
    refine ⟨a :: w, by simpa using hl, ?_⟩
    have := cell_append (D := D) C f [a] w x
    simp only [run] at this
    rw [this] at hw; exact hw

/-- Undoing one step for `k` candidates (one per wheel) at once needs `∏ n i - 1` operations. -/
theorem wheels_long {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hc : Pairwise fun i j => (n i).Coprime (n j))
    (N : ℕ) (h : ForcesIn (wheels n) (Returned fun i => ⟨i, 0⟩) N Finset.univ
      (fun i => (wheels n).move () ⟨i, 0⟩)) :
    ∏ i, n i ≤ N + 1 := by
  obtain ⟨w, hl, hw⟩ := h.play ⟨0, hk⟩ (Finset.mem_univ _)
  have hblind : ∀ (w : List Unit) s t, tr (wheels n) w s = tr (wheels n) w t := by
    intro w
    induction w with
    | nil => intro s t; rfl
    | cons a w ih => intro s t; simp only [tr]; rw [ih _ ((wheels n).move a t)]
  refine le_trans (Nat.le_of_dvd (Nat.succ_pos w.length) ?_) (Nat.succ_le_succ hl)
  refine Finset.prod_dvd_of_isRelPrime
    (fun i _ j _ hij => Nat.coprime_iff_isRelPrime.1 (hc hij)) fun i _ => ?_
  have := hw i (mem_cell.2 ⟨Finset.mem_univ _, hblind _ _ _⟩)
  change run (wheels n) w ⟨i, 0 + 1⟩ = _ at this
  rw [wheels_run] at this
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast; rw [← this]; ring

variable (D) in
/-- Agreement on all words of length at most `k`. -/
def indistK (k : ℕ) : Setoid S where
  r s t := ∀ w : List A, w.length ≤ k → tr D w s = tr D w t
  iseqv := ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm, fun h h' w hw => (h w hw).trans (h' w hw)⟩

theorem indistK_stable (k : ℕ) (h : ∀ s t, indistK D k s t → indistK D (k+1) s t) :
    ∀ s t, indistK D k s t → Indist D s t := by
  intro s t hst w
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih =>
    have h1 := h s t hst
    have h2 : D.read a s = D.read a t := by
      have := h1 [a] (by simp); simpa [tr] using this
    have h3 : indistK D k (D.move a s) (D.move a t) := by
      intro v hv
      have := h1 (a :: v) (by simpa using hv)
      simp only [tr, List.cons.injEq] at this; exact this.2
    simp only [tr]; rw [h2, ih _ _ h3]

theorem indistK_card [Finite S] [Nonempty S] (k : ℕ) :
    (∀ s t, indistK D k s t → Indist D s t) ∨ k + 1 ≤ Nat.card (Quotient (indistK D k)) := by
  induction k with
  | zero =>
    right
    have : Nonempty (Quotient (indistK D 0)) := ‹Nonempty S›.map (Quotient.mk _)
    exact Nat.succ_le_of_lt Nat.card_pos
  | succ k ih =>
    have hle : ∀ s t, indistK D (k+1) s t → indistK D k s t := fun s t h w hw => h w (by omega)
    by_cases hs : ∀ s t, indistK D k s t → indistK D (k+1) s t
    · left; exact fun s t h => indistK_stable k hs s t (hle s t h)
    · rcases ih with ih | ih
      · exact absurd (fun s t h w _ => ih s t h w) hs
      right
      let φ : Quotient (indistK D (k+1)) → Quotient (indistK D k) :=
        Quotient.map id fun s t h => hle s t h
      have hsur : Function.Surjective φ := by
        rintro ⟨s⟩; exact ⟨Quotient.mk _ s, rfl⟩
      push Not at hs
      obtain ⟨s, t, h1, h2⟩ := hs
      have hni : ¬ Function.Injective φ := fun hi =>
        h2 (Quotient.exact (hi (a₁ := Quotient.mk _ s) (a₂ := Quotient.mk _ t) (Quotient.sound h1)))
      have hge := Nat.card_le_card_of_surjective φ hsur
      have hne : Nat.card (Quotient (indistK D (k+1))) ≠ Nat.card (Quotient (indistK D k)) := fun he =>
        hni ((Nat.bijective_iff_surjective_and_card φ).2 ⟨hsur, he⟩).1
      omega

/-- Two distinguishable states are told apart by a word of length at most `|S| - 1`. -/
theorem short_word [Finite S] {s t : S} (h : ¬ Indist D s t) :
    ∃ w, w.length ≤ Nat.card S - 1 ∧ tr D w s ≠ tr D w t := by
  by_contra hc
  push Not at hc
  have : Nonempty S := ⟨s⟩
  have hpos : 0 < Nat.card S := Nat.card_pos
  rcases indistK_card (D := D) (Nat.card S - 1) with h1 | h1
  · exact h (h1 s t hc)
  · have hsur : Function.Surjective (Quotient.mk (indistK D (Nat.card S - 1))) := Quotient.mk_surjective
    have hle := Nat.card_le_card_of_surjective _ hsur
    have hinj := ((Nat.bijective_iff_surjective_and_card _).2 ⟨hsur, by omega⟩).1
    exact h (by rw [hinj (Quotient.sound hc)]; exact fun _ => rfl)

/-- Under `NoMergeMod`, `(|C| - 1)(|S| - 1)` operations suffice to learn everything. -/
theorem identify_fast [Finite S] (h : NoMergeMod D) (q : I → Q) (m : ℕ) : ∀ (C : Finset I) (f : I → S),
    C.card ≤ m + 1 → (∀ x ∈ C, ∀ y ∈ C, Indist D (f x) (f y) → q x = q y) →
    ForcesIn D (Settles q) (m * (Nat.card S - 1)) C f := by
  induction m with
  | zero =>
    intro C f hc _
    exact .done fun x hx y hy => by rw [Finset.card_le_one.1 (by omega) x hx y hy]
  | succ m ih =>
    intro C f hc hq
    by_cases hs : Settles q C f
    · exact .done hs
    simp only [Settles, not_forall] at hs
    obtain ⟨x, hx, y, hy, hxy⟩ := hs
    obtain ⟨w, hl, hw⟩ := short_word fun hI => hxy (hq x hx y hy hI)
    refine (ForcesIn.word (n := m * (Nat.card S - 1)) w ⟨x, hx⟩ fun z _ => ?_).le _ (by
      rw [Nat.succ_mul]; omega)
    have hK : cell D C f w z ⊆ C := Finset.filter_subset _ _
    have hlt : (cell D C f w z).card < C.card := Finset.card_lt_card
      ⟨hK, fun hh => hw ((mem_cell.1 (hh hx)).2.trans (mem_cell.1 (hh hy)).2.symm)⟩
    exact ih _ _ (by omega) fun a ha b hb hI => hq a (hK ha) b (hK hb)
      (h.word w ((mem_cell.1 ha).2.trans (mem_cell.1 hb).2.symm) hI)

theorem ForcesIn.bind {G H : Finset I → (I → S) → Prop} {n m : ℕ} {C f} (h : ForcesIn D G n C f)
    (k : ∀ C' f', C' ⊆ C → (∀ x ∈ C', ∃ w, f' x = run D w (f x)) → G C' f' → ForcesIn D H m C' f') :
    ForcesIn D H (n + m) C f := by
  induction h with
  | done h =>
    exact (k _ _ (Finset.Subset.refl _) (fun x _ => ⟨[], rfl⟩) h).le _ (by omega)
  | @act n C f a _ ih =>
    rw [show n + 1 + m = (n + m) + 1 by ring]
    refine .act a fun x hx => ih x hx fun C' f' hs hr hg =>
      k C' f' (hs.trans (Finset.filter_subset _ _)) (fun y hy => ?_) hg
    obtain ⟨w, hw⟩ := hr y hy
    exact ⟨a :: w, hw⟩

theorem ForcesIn.settled {q : I → Q} {n C f} (h : ForcesIn D (Settles q) n C f)
    (hf : ∀ x ∈ C, ∀ y ∈ C, q x = q y → f x = f y) :
    ForcesIn D (fun C' f' => ∀ x ∈ C', ∀ y ∈ C', q x = q y ∧ f' x = f' y) n C f := by
  induction h with
  | done h => exact .done fun x hx y hy => ⟨h x hx y hy, hf x hx y hy (h x hx y hy)⟩
  | act a _ ih =>
    refine .act a fun x hx => ih x hx fun y hy z hz hq => ?_
    exact congrArg (D.move a) (hf y (mem_cell.1 hy).1 z (mem_cell.1 hz).1 hq)

theorem short_path [Finite S] (s : S) (n : ℕ) : ∀ w : List A, w.length ≤ n →
    ∃ v : List A, v.length ≤ Nat.card S - 1 ∧ run D v s = run D w s := by
  induction n with
  | zero => intro w hw; exact ⟨w, by omega, rfl⟩
  | succ n ih =>
    intro w hw
    by_cases hl : w.length ≤ Nat.card S - 1
    · exact ⟨w, hl, rfl⟩
    have hni : ¬ Function.Injective fun i : Fin (w.length + 1) => run D (w.take i) s := by
      intro hi
      have := Nat.card_le_card_of_injective _ hi
      rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hj := j.2
    have hlt' : (i : ℕ) < j := hlt
    obtain ⟨v, hv, he⟩ := ih (w.take i ++ w.drop j) (by simp; omega)
    refine ⟨v, hv, he.trans ?_⟩
    rw [run_append, hij, ← run_append, List.take_append_drop]

/-- If moreover every two states can be told apart, undoing any play is cheap too:
at most `|C| (|S| - 1)` operations.  Only what cannot be known makes undoing expensive. -/
theorem undo_fast [Finite S] (hM : NoMerge D) (hU : Undoable D) (hI : ∀ s t, Indist D s t → s = t)
    (m : ℕ) (C : Finset I) (f : I → S) (hc : C.card ≤ m + 1) (u : List A)
    (hu : ∀ x ∈ C, ∀ y ∈ C, tr D u (f x) = tr D u (f y)) :
    ForcesIn D (Returned f) ((m + 1) * (Nat.card S - 1)) C (fun y => run D u (f y)) := by
  have hMod : NoMergeMod D := fun a s t hr h => by rw [hM a s t hr (hI _ _ h)]; exact fun _ => rfl
  have h1 := identify_fast hMod f m C (fun y => run D u (f y)) hc fun x hx y hy h =>
    hM.word u (hu x hx y hy) (hI _ _ h)
  -- all candidates left now have the same start, hence the same position
  have h2 : ForcesIn D (fun C' f' => ∀ x ∈ C', ∀ y ∈ C', f x = f y ∧ f' x = f' y)
      (m * (Nat.card S - 1)) C (fun y => run D u (f y)) := by
    refine ForcesIn.settled h1 fun x _ y _ h => by rw [h]
  rw [Nat.succ_mul]
  refine h2.bind fun C' f' hs hr hg => ?_
  rcases C'.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .done fun x hx => absurd hx (Finset.notMem_empty x)
  obtain ⟨w, hw⟩ := hr x hx
  obtain ⟨b, hb⟩ := hU.word (u ++ w) (f x)
  obtain ⟨v, hv, he⟩ := short_path (D := D) (f' x) b.length b le_rfl
  have hfin : run D v (f' x) = f x := by
    rw [he, hw]; simpa only [run_append] using hb
  refine (ForcesIn.word (n := 0) v ⟨x, hx⟩ fun z _ => .done fun y hy => ?_).le _ (by omega)
  have hy' := hg y (mem_cell.1 hy).1 x hx
  change run D v (f' y) = f y
  rw [hy'.2, hfin, hy'.1]

/-! ## Free knowledge has no finite arity either -/
/-- Every operation shows the state; operation `i` destroys candidate `i` (sends it to `none`). -/
def fragile (k : ℕ) : Device (Option (Fin k)) (Fin k) (Option (Fin k)) where
  read _ s := s
  move i s := if s = some i then none else s

/-- From the candidates `C`, the state can be identified at no cost. -/
def FreelyIdentifies (D : Device S A O) (C : Finset S) : Prop :=
  Forces D (fun C' f' => Returned id C' f' ∧ Settles id C' f') C id

theorem free_no_finite_arity (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : Finset (Option (Fin k)), B.card = k ∧ Forces (fragile k) (Settles id) B id ∧
      ¬ FreelyIdentifies (fragile k) B ∧ ∀ C ⊂ B, FreelyIdentifies (fragile k) C := by
  have hB : ∀ s, s ∈ Finset.univ.map (Function.Embedding.some (α := Fin k)) ↔ ∃ i, s = some i := by
    intro s; simp [eq_comm]
  have hset : ∀ (C : Finset (Option (Fin k))) i x, Settles id (cell (fragile k) C id [i] x)
      (fun y => (fragile k).move i (id y)) := by
    intro C i x a ha b hb
    have := (mem_cell.1 ha).2.trans (mem_cell.1 hb).2.symm
    simpa [tr, fragile] using this
  refine ⟨Finset.univ.map (Function.Embedding.some (α := Fin k)), by simp, .act ⟨0, by omega⟩ fun x _ => .done (hset _ _ x), ?_, ?_⟩
  · intro h
    cases h with
    | done h =>
      have := h.2 (some ⟨0, by omega⟩) ((hB _).2 ⟨_, rfl⟩) (some ⟨1, by omega⟩) ((hB _).2 ⟨_, rfl⟩)
      simp at this
    | act a h =>
      have hm := (hB _).2 ⟨a, rfl⟩
      obtain ⟨w, hw⟩ := (h _ hm).play _ (mem_cell.2 ⟨hm, rfl⟩)
      have h1 := hw.1 (some a) (mem_cell.2 ⟨mem_cell.2 ⟨hm, rfl⟩, rfl⟩)
      have hdead : ∀ w, run (fragile k) w none = none := by
        intro w
        induction w with
        | nil => rfl
        | cons a w ih => simpa [run, fragile] using ih
      have h2 : (fragile k).move a (id (some a)) = none := by simp [fragile]
      simp only [h2, hdead] at h1
      exact absurd h1 (by simp)
  · rintro C ⟨hs, hn⟩
    obtain ⟨s, hsB, hsC⟩ := Finset.not_subset.1 hn
    obtain ⟨i, rfl⟩ := (hB s).1 hsB
    refine .act i fun x _ => .done ⟨fun y hy => ?_, hset _ _ x⟩
    have : y ≠ some i := by rintro rfl; exact hsC (mem_cell.1 hy).1
    simp [fragile, this]

/-- NEXT PROBLEM (not proved, stated only): does an unsafe set always show its loss after a play of
polynomial length? -/
def ShortLossWitness : Prop := ∃ c : ℕ, ∀ (n : ℕ) (A O : Type) (D : Device (Fin n) A O)
  (B : Finset (Fin n)), ¬ SafeSet D B → ∃ u : List A, u.length ≤ (n + 1) ^ c ∧
    ∃ x ∈ B, ¬ Forces D (Returned id) (cell D B id u x) (run D u)

end RC
#print axioms RC.learn_all_and_return
#print axioms RC.wheels_long
#print axioms RC.nothing_lost_tfae
#print axioms RC.return_theorem
#print axioms RC.knowledge_pairwise
#print axioms RC.identify
#print axioms RC.no_question_lost_iff
#print axioms RC.free_pairwise
#print axioms RC.control_no_finite_arity
#print axioms RC.shy_pairs
#print axioms RC.shy_not
#print axioms RC.wheels_noMerge
#print axioms RC.wheels_undoable
#print axioms RC.short_word
#print axioms RC.identify_fast
#print axioms RC.undo_fast
#print axioms RC.free_no_finite_arity
