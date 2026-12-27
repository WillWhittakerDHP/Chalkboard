import Mathlib

/-! Primitive: one distinction (`mark`) and change (`act`). Everything else is defined. -/
namespace Begin

universe u v
variable {S : Type u} {A : Type v}

/-- Situations with one drawable distinction, and changes. -/
structure World (S : Type u) (A : Type v) where
  mark : S → Bool
  act : A → S → S

/-- A course of inquiry: stop, draw the distinction and branch, or make a change. -/
inductive Plan (A : Type v)
  | stop : Plan A
  | look : (Bool → Plan A) → Plan A
  | move : A → Plan A → Plan A

namespace World
variable (W : World S A)

/-- Where a run ends. -/
def fin : Plan A → S → S
  | .stop, s => s
  | .look k, s => fin (k (W.mark s)) s
  | .move a e, s => fin e (W.act a s)

/-- Two origins leave the same record. -/
def Alike : Plan A → S → S → Prop
  | .stop, _, _ => True
  | .look k, s, t => W.mark s = W.mark t ∧ Alike (k (W.mark s)) s t
  | .move a e, s, t => Alike e (W.act a s) (W.act a t)

/-- Carry out a word of changes. -/
def go (w : List A) (s : S) : S := w.foldl (fun x a => W.act a x) s

@[simp] lemma go_nil (s : S) : W.go [] s = s := rfl
@[simp] lemma go_cons (a : A) (w : List A) (s : S) : W.go (a :: w) s = W.go w (W.act a s) := rfl

/-- Derived identity: no change ever brings out a difference. -/
def Same (s t : S) : Prop := ∀ w, W.mark (W.go w s) = W.mark (W.go w t)

lemma Same.refl (s : S) : W.Same s s := fun _ => rfl
variable {W} in
lemma Same.symm {s t : S} (h : W.Same s t) : W.Same t s := fun w => (h w).symm
variable {W} in
lemma Same.trans {r s t : S} (h : W.Same r s) (k : W.Same s t) : W.Same r t :=
  fun w => (h w).trans (k w)
variable {W} in
lemma Same.act {s t : S} (h : W.Same s t) (a : A) : W.Same (W.act a s) (W.act a t) :=
  fun w => h (a :: w)

lemma alike_refl (e : Plan A) : ∀ s, W.Alike e s s := by
  induction e with
  | stop => intro; trivial
  | look k ih => intro s; exact ⟨rfl, ih _ _⟩
  | move a e ih => intro s; exact ih _

lemma alike_symm (e : Plan A) : ∀ s t, W.Alike e s t → W.Alike e t s := by
  induction e with
  | stop => intros; trivial
  | look k ih => intro s t h; exact ⟨h.1.symm, h.1 ▸ ih _ _ _ h.2⟩
  | move a e ih => intro s t h; exact ih _ _ h

lemma alike_trans (e : Plan A) : ∀ r s t, W.Alike e r s → W.Alike e s t → W.Alike e r t := by
  induction e with
  | stop => intros; trivial
  | look k ih => intro r s t h h'; exact ⟨h.1.trans h'.1, ih _ _ _ _ h.2 (h.1 ▸ h'.2)⟩
  | move a e ih => intro r s t h h'; exact ih _ _ _ h h'

lemma alike_of_same (e : Plan A) : ∀ s t, W.Same s t → W.Alike e s t := by
  induction e with
  | stop => intros; trivial
  | look k ih => intro s t h; exact ⟨h [], ih _ _ _ h⟩
  | move a e ih => intro s t h; exact ih _ _ (h.act a)

/-- Runs of the same plan with the same record make the same changes. -/
lemma fin_same (e : Plan A) : ∀ s t, W.Same s t → W.Same (W.fin e s) (W.fin e t) := by
  induction e with
  | stop => intro s t h; exact h
  | look k ih =>
      intro s t h
      have : W.mark s = W.mark t := h []
      simp only [fin, this]; exact ih _ _ _ h
  | move a e ih => intro s t h; exact ih _ _ (h.act a)

/-! ### Questions as demands for distinctions, and two ways to settle them -/

/-- Settled about the origin: possibilities `P` still sharing a record make no demand `Q`. -/
def SettlesOrigin (P : Set S) (Q : S → S → Prop) (e : Plan A) : Prop :=
  ∀ s ∈ P, ∀ t ∈ P, W.Alike e s t → ¬ Q s t

/-- Settled about the present: the same demand, made of where the run has got to. -/
def SettlesPresent (P : Set S) (Q : S → S → Prop) (e : Plan A) : Prop :=
  ∀ s ∈ P, ∀ t ∈ P, W.Alike e s t → ¬ Q (W.fin e s) (W.fin e t)

/-- A demand is fair when it never asks to separate the identical. -/
def Fair (Q : S → S → Prop) : Prop := ∀ s t, Q s t → ¬ W.Same s t

/-- The largest fair question: which situation, up to identity? -/
def Which (s t : S) : Prop := ¬ W.Same s t

/-- Restriction and weakening. -/
theorem SettlesOrigin.mono {P P' : Set S} {Q Q' : S → S → Prop} {e : Plan A}
    (h : W.SettlesOrigin P Q e) (hP : P' ⊆ P) (hQ : ∀ s t, Q' s t → Q s t) :
    W.SettlesOrigin P' Q' e :=
  fun s hs t ht hst hq => h s (hP hs) t (hP ht) hst (hQ _ _ hq)

/-- Only fair questions about the origin are ever settled. -/
theorem fair_of_settlesOrigin {Q : S → S → Prop} {e : Plan A}
    (h : W.SettlesOrigin Set.univ Q e) : W.Fair Q :=
  fun s t hq hs => h s trivial t trivial (W.alike_of_same e s t hs) hq

/-! ### Sequence -/

def _root_.Begin.Plan.seq : Plan A → Plan A → Plan A
  | .stop, f => f
  | .look k, f => .look (fun b => (k b).seq f)
  | .move a e, f => .move a (e.seq f)

lemma fin_seq (e f : Plan A) : ∀ s, W.fin (e.seq f) s = W.fin f (W.fin e s) := by
  induction e with
  | stop => intro; rfl
  | look k ih => intro s; exact ih _ _
  | move a e ih => intro s; exact ih _

lemma alike_seq (e f : Plan A) : ∀ s t, W.Alike (e.seq f) s t ↔
    W.Alike e s t ∧ W.Alike f (W.fin e s) (W.fin e t) := by
  induction e with
  | stop => intro s t; simp [Plan.seq, Alike, fin]
  | look k ih =>
      intro s t
      simp only [Plan.seq, Alike, fin, ih, and_assoc]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, h1, h ▸ h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, h1, by rw [h] at h2 ⊢; exact h2⟩
  | move a e ih => intro s t; exact ih _ _

/-- What is settled about the origin is never lost. -/
theorem SettlesOrigin.seq {P : Set S} {Q : S → S → Prop} {e : Plan A}
    (h : W.SettlesOrigin P Q e) (f : Plan A) : W.SettlesOrigin P Q (e.seq f) :=
  fun s hs t ht hst => h s hs t ht ((W.alike_seq e f s t).1 hst).1

/-- About the present, full identity survives any continuation (weaker answers need not:
`present_expires`). -/
theorem SettlesPresent.which_seq {P : Set S} {e : Plan A}
    (h : W.SettlesPresent P W.Which e) (f : Plan A) :
    W.SettlesPresent P W.Which (e.seq f) := by
  intro s hs t ht hst
  have := h s hs t ht ((W.alike_seq e f s t).1 hst).1
  simp only [Which, not_not, fin_seq] at this ⊢
  exact W.fin_same f _ _ this

/-- An answer about the origin gives one about the present. -/
theorem SettlesOrigin.toPresent {P : Set S} {e : Plan A}
    (h : W.SettlesOrigin P W.Which e) : W.SettlesPresent P W.Which e := by
  intro s hs t ht hst hq
  exact hq (W.fin_same e _ _ (not_not.1 (h s hs t ht hst)))

/-! ### Plans that follow a word -/

def after : List A → Plan A → Plan A
  | [], e => e
  | a :: w, e => .move a (after w e)

lemma alike_after (w : List A) (e : Plan A) : ∀ s t,
    W.Alike (after w e) s t ↔ W.Alike e (W.go w s) (W.go w t) := by
  induction w with
  | nil => intros; rfl
  | cons a w ih => intro s t; exact ih _ _

lemma fin_after (w : List A) (e : Plan A) : ∀ s,
    W.fin (after w e) s = W.fin e (W.go w s) := by
  induction w with
  | nil => intros; rfl
  | cons a w ih => intro s; exact ih _

/-- Look before every step of a word and at its end. -/
def follow : List A → Plan A
  | [] => .look fun _ => .stop
  | a :: w => .look fun _ => .move a (follow w)

lemma mark_of_follow (w : List A) : ∀ s t, W.Alike (follow w) s t →
    ∀ v, v <+: w → W.mark (W.go v s) = W.mark (W.go v t) := by
  induction w with
  | nil => intro s t h v hv; rw [List.prefix_nil.1 hv]; exact h.1
  | cons a w ih =>
      intro s t h v hv
      cases v with
      | nil => exact h.1
      | cons b v =>
          obtain ⟨rfl, hv'⟩ := List.cons_prefix_cons.1 hv
          exact ih _ _ h.2 v hv'

/-- One fair separation can always be made. -/
theorem pair_settled {s t : S} (h : ¬ W.Same s t) :
    ∃ e, W.SettlesOrigin Set.univ (fun x y => x = s ∧ y = t) e := by
  simp only [Same, not_forall] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨follow w, ?_⟩
  rintro x - y - hxy ⟨rfl, rfl⟩
  exact hw (W.mark_of_follow w _ _ hxy w List.prefix_rfl)

/-! ### First theorem: about the present, identity can always be reached -/

/-- In a finite world one run settles where one now is, up to derived identity. -/
theorem present_settleable [Finite S] (P : Set S) :
    ∃ e, W.SettlesPresent P W.Which e := by
  classical
  suffices H : ∀ n, ∀ P : Set S, P.ncard ≤ n → ∃ e, W.SettlesPresent P W.Which e from
    H _ P le_rfl
  intro n
  induction n with
  | zero =>
      intro P hP
      have : P = ∅ := (Set.ncard_eq_zero (Set.toFinite P)).1 (by omega)
      exact ⟨.stop, by simp [SettlesPresent, this]⟩
  | succ n ih =>
      intro P hP
      by_cases hall : ∀ s ∈ P, ∀ t ∈ P, W.Same s t
      · exact ⟨.stop, fun s hs t ht _ hq => hq (hall s hs t ht)⟩
      push Not at hall
      obtain ⟨s, hs, t, ht, hst⟩ := hall
      simp only [Same, not_forall] at hst
      obtain ⟨w, hw⟩ := hst
      let R : Bool → Set S := fun b => {x ∈ P | W.mark (W.go w x) = b}
      have hR : ∀ b, ((W.go w) '' R b).ncard ≤ n := by
        intro b
        have hlt : (R b).ncard < P.ncard := by
          apply Set.ncard_lt_ncard _ (Set.toFinite P)
          refine ⟨fun x hx => hx.1, fun hsub => hw ?_⟩
          rw [(hsub hs).2, (hsub ht).2]
        have := Set.ncard_image_le (f := W.go w) (Set.toFinite (R b))
        omega
      choose e he using fun b => ih _ (hR b)
      refine ⟨after w (.look e), ?_⟩
      intro x hx y hy hxy
      rw [alike_after] at hxy
      obtain ⟨hm, hxy⟩ := hxy
      simp only [fin_after, fin]
      have := he (W.mark (W.go w x)) _ ⟨x, ⟨hx, rfl⟩, rfl⟩ _ ⟨y, ⟨hy, hm.symm⟩, rfl⟩ hxy
      rwa [← hm]

/-- So every fair question about the present is settleable, and they are settled together. -/
theorem present_all_fair [Finite S] (P : Set S) :
    ∃ e, ∀ Q, W.Fair Q → W.SettlesPresent P Q e := by
  obtain ⟨e, he⟩ := W.present_settleable P
  exact ⟨e, fun Q hQ s hs t ht hst hq => he s hs t ht hst (hQ _ _ hq)⟩

/-! ### Two escapes: no choice among changes, or no loss under change -/

/-- With at most one kind of change, the origin is always recoverable. -/
theorem origin_of_single [Finite S] [Subsingleton A] :
    ∃ e, W.SettlesOrigin Set.univ W.Which e := by
  classical
  have := Fintype.ofFinite S
  have hw : ∀ p : S × S, ∃ w, W.Which p.1 p.2 → W.mark (W.go w p.1) ≠ W.mark (W.go w p.2) := by
    intro p
    by_cases h : W.Same p.1 p.2
    · exact ⟨[], fun k => absurd h k⟩
    · obtain ⟨w, hw⟩ := not_forall.1 h
      exact ⟨w, fun _ => hw⟩
  choose w hw using hw
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨.stop, fun s => isEmptyElim s⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (S × S))
    (fun p => (w p).length) Finset.univ_nonempty
  refine ⟨follow (w m), fun s _ t _ hst hq => hw (s, t) hq ?_⟩
  refine W.mark_of_follow _ _ _ hst _ ?_
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · have := hm (s, t) (Finset.mem_univ _)
    simp only [List.length_take]; omega
  · intros; exact Subsingleton.elim _ _

/-- Change that never merges what identity separates. -/
def Lossless : Prop := ∀ a s t, W.Same (W.act a s) (W.act a t) → W.Same s t

lemma same_of_fin (hL : W.Lossless) (e : Plan A) : ∀ s t, W.Alike e s t →
    W.Same (W.fin e s) (W.fin e t) → W.Same s t := by
  induction e with
  | stop => intro s t _ h; exact h
  | look k ih =>
      intro s t h h'
      simp only [fin, ← h.1] at h'
      exact ih _ _ _ h.2 h'
  | move a e ih => intro s t h h'; exact hL a _ _ (ih _ _ h h')

/-- Without loss, origin and present are one question, for every plan. -/
theorem origin_iff_present (hL : W.Lossless) (P : Set S) (e : Plan A) :
    W.SettlesOrigin P W.Which e ↔ W.SettlesPresent P W.Which e :=
  ⟨fun h => h.toPresent, fun h s hs t ht hst hq =>
    hq (W.same_of_fin hL e s t hst (not_not.1 (h s hs t ht hst)))⟩

theorem origin_of_lossless [Finite S] (hL : W.Lossless) :
    ∃ e, W.SettlesOrigin Set.univ W.Which e := by
  obtain ⟨e, he⟩ := W.present_settleable Set.univ
  exact ⟨e, (W.origin_iff_present hL _ e).2 he⟩

/-- On a finite world, injective changes are lossless. -/
theorem lossless_of_injective [Finite S] (h : ∀ a, Function.Injective (W.act a)) :
    W.Lossless := by
  let σ : Setoid S := ⟨W.Same, Same.refl W, Same.symm, Same.trans⟩
  intro a s t hst
  let g : Quotient σ → Quotient σ := Quotient.map (W.act a) (fun _ _ h => Same.act h a)
  have hs : Function.Surjective g := by
    rintro ⟨y⟩
    obtain ⟨x, rfl⟩ := Finite.surjective_of_injective (h a) y
    exact ⟨Quotient.mk σ x, rfl⟩
  have hi := Finite.injective_iff_surjective.2 hs
  exact Quotient.exact (@hi (Quotient.mk σ s) (Quotient.mk σ t) (Quotient.sound hst))

/-! ### Conjunction -/

/-- `Q` about the origin can be settled by some single run. -/
def Settleable (Q : S → S → Prop) : Prop := ∃ e, W.SettlesOrigin Set.univ Q e

/-- Joint settlement is free exactly when identity of the origin is settleable. -/
theorem conj_iff_which [Finite S] :
    (∀ Q R, W.Settleable Q → W.Settleable R → W.Settleable fun s t => Q s t ∨ R s t) ↔
      W.Settleable W.Which := by
  classical
  constructor
  · intro H
    have := Fintype.ofFinite S
    have key : ∀ F : Finset (S × S), W.Settleable fun s t => (s, t) ∈ F ∧ W.Which s t := by
      intro F
      induction F using Finset.induction_on with
      | empty => exact ⟨.stop, by simp [SettlesOrigin]⟩
      | insert p F _ ih =>
          have hp : W.Settleable fun s t => (s = p.1 ∧ t = p.2) ∧ W.Which s t := by
            by_cases h : W.Same p.1 p.2
            · refine ⟨.stop, ?_⟩
              rintro s - t - - ⟨⟨rfl, rfl⟩, hq⟩
              exact hq h
            · obtain ⟨e, he⟩ := W.pair_settled h
              exact ⟨e, he.mono W subset_rfl fun _ _ h => h.1⟩
          obtain ⟨e, he⟩ := H _ _ hp ih
          refine ⟨e, he.mono W subset_rfl ?_⟩
          rintro s t ⟨hm, hq⟩
          rcases Finset.mem_insert.1 hm with rfl | hm
          · exact Or.inl ⟨⟨rfl, rfl⟩, hq⟩
          · exact Or.inr ⟨hm, hq⟩
    obtain ⟨e, he⟩ := key Finset.univ
    exact ⟨e, he.mono W subset_rfl fun _ _ h => ⟨Finset.mem_univ _, h⟩⟩
  · rintro ⟨e, he⟩ Q R ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨e, he.mono W subset_rfl ?_⟩
    rintro s t (h | h)
    · exact W.fair_of_settlesOrigin hf s t h
    · exact W.fair_of_settlesOrigin hg s t h

/-- Obstruction: if some equally marked set has two members merged by each change,
no run settles the origin on it. -/
theorem no_run_of_merging (P : Set S) (hne : ∃ s ∈ P, ∃ t ∈ P, s ≠ t)
    (hm : ∀ s ∈ P, ∀ t ∈ P, W.mark s = W.mark t)
    (ha : ∀ a, ∃ s ∈ P, ∃ t ∈ P, s ≠ t ∧ W.act a s = W.act a t) (e : Plan A) :
    ∃ s ∈ P, ∃ t ∈ P, s ≠ t ∧ W.Alike e s t := by
  induction e with
  | stop => obtain ⟨s, hs, t, ht, h⟩ := hne; exact ⟨s, hs, t, ht, h, trivial⟩
  | look k ih =>
      obtain ⟨p, hp, _⟩ := hne
      obtain ⟨s, hs, t, ht, h, h'⟩ := ih (W.mark p)
      exact ⟨s, hs, t, ht, h, hm s hs t ht, by rw [hm s hs p hp]; exact h'⟩
  | move a e _ =>
      obtain ⟨s, hs, t, ht, h, h'⟩ := ha a
      exact ⟨s, hs, t, ht, h, by simp only [Alike, h']; exact W.alike_refl e _⟩

/-! ### Rival order: supposition before change.
"Had I done `w`" is available for every word from one unspent origin. -/

def Supposes (L : List (List A)) (Q : S → S → Prop) : Prop :=
  ∀ s t, (∀ w ∈ L, W.mark (W.go w s) = W.mark (W.go w t)) → ¬ Q s t

def Supposable (Q : S → S → Prop) : Prop := ∃ L, W.Supposes L Q

/-- In the rival, conjunction is unconditional. -/
theorem Supposable.or {Q R : S → S → Prop} (hQ : W.Supposable Q) (hR : W.Supposable R) :
    W.Supposable fun s t => Q s t ∨ R s t := by
  obtain ⟨L, hL⟩ := hQ
  obtain ⟨M, hM⟩ := hR
  refine ⟨L ++ M, fun s t h => ?_⟩
  rintro (hq | hq)
  · exact hL s t (fun w hw => h w (List.mem_append_left _ hw)) hq
  · exact hM s t (fun w hw => h w (List.mem_append_right _ hw)) hq

/-- Every plan is covered by finitely many suppositions. -/
theorem Settleable.supposable {Q : S → S → Prop} (h : W.Settleable Q) : W.Supposable Q := by
  have key : ∀ e : Plan A, ∃ L : List (List A), ∀ s t,
      (∀ w ∈ L, W.mark (W.go w s) = W.mark (W.go w t)) → W.Alike e s t := by
    intro e
    induction e with
    | stop => exact ⟨[], fun _ _ _ => trivial⟩
    | look k ih =>
        choose L hL using ih
        refine ⟨[] :: (L true ++ L false), fun s t h => ⟨h [] (by simp), ?_⟩⟩
        apply hL
        intro w hw
        apply h
        cases hb : W.mark s <;> simp [hb] at hw <;> simp [hw]
    | move a e ih =>
        obtain ⟨L, hL⟩ := ih
        exact ⟨L.map (a :: ·), fun s t h => hL _ _ fun w hw =>
          h (a :: w) (List.mem_map_of_mem hw)⟩
  obtain ⟨e, he⟩ := h
  obtain ⟨L, hL⟩ := key e
  exact ⟨L, fun s t h => he s trivial t trivial (hL s t h)⟩

/-- In a finite world supposition settles exactly the fair questions. -/
theorem supposable_iff_fair [Finite S] (Q : S → S → Prop) : W.Supposable Q ↔ W.Fair Q := by
  classical
  constructor
  · rintro ⟨L, hL⟩ s t hq hs
    exact hL s t (fun w _ => hs w) hq
  · intro hQ
    have := Fintype.ofFinite S
    have hw : ∀ p : S × S, ∃ w, W.Which p.1 p.2 →
        W.mark (W.go w p.1) ≠ W.mark (W.go w p.2) := by
      intro p
      by_cases h : W.Same p.1 p.2
      · exact ⟨[], fun k => absurd h k⟩
      · obtain ⟨w, hw⟩ := not_forall.1 h
        exact ⟨w, fun _ => hw⟩
    choose w hw using hw
    refine ⟨(Finset.univ : Finset (S × S)).toList.map w, fun s t h hq => ?_⟩
    exact hw (s, t) (hQ s t hq) (h _ (List.mem_map_of_mem (by simp)))

/-! ### Rival order: identity before change -/

/-- If identity is read off the mark first, change descends to it iff the derived identity
adds nothing. -/
theorem identity_first_iff :
    (∀ a s t, W.mark s = W.mark t → W.mark (W.act a s) = W.mark (W.act a t)) ↔
      ∀ s t, W.mark s = W.mark t ↔ W.Same s t := by
  constructor
  · intro h s t
    refine ⟨fun hst w => ?_, fun hs => hs []⟩
    induction w generalizing s t with
    | nil => exact hst
    | cons a w ih => exact ih _ _ (h a s t hst)
  · intro h a s t hst
    exact (h s t).1 hst [a]

/-- Derived identity is the largest change-stable relation refining the mark. -/
theorem same_greatest (r : S → S → Prop) (hm : ∀ s t, r s t → W.mark s = W.mark t)
    (ha : ∀ a s t, r s t → r (W.act a s) (W.act a t)) : ∀ s t, r s t → W.Same s t := by
  intro s t h w
  induction w generalizing s t with
  | nil => exact hm _ _ h
  | cons a w ih => exact ih _ _ (ha a _ _ h)

end World

/-! ### Maps -/

/-- A map of worlds, translating changes. -/
structure Map {S' : Type*} {A' : Type*} (W : World S A) (V : World S' A') where
  st : S → S'
  ch : A → A'
  mark_eq : ∀ s, V.mark (st s) = W.mark s
  act_eq : ∀ a s, V.act (ch a) (st s) = st (W.act a s)

def Plan.map {A' : Type*} (g : A → A') : Plan A → Plan A'
  | .stop => .stop
  | .look k => .look fun b => (k b).map g
  | .move a e => .move (g a) (e.map g)

namespace Map
variable {S' : Type*} {A' : Type*} {S'' : Type*} {A'' : Type*}
variable {W : World S A} {V : World S' A'} {U : World S'' A''}

def id (W : World S A) : Map W W := ⟨fun s => s, fun a => a, fun _ => rfl, fun _ _ => rfl⟩

def comp (g : Map V U) (f : Map W V) : Map W U where
  st := g.st ∘ f.st
  ch := g.ch ∘ f.ch
  mark_eq s := by simp [g.mark_eq, f.mark_eq]
  act_eq a s := by simp [g.act_eq, f.act_eq]

lemma alike (f : Map W V) (e : Plan A) : ∀ s t,
    V.Alike (e.map f.ch) (f.st s) (f.st t) ↔ W.Alike e s t := by
  induction e with
  | stop => intros; rfl
  | look k ih => intro s t; simp only [Plan.map, World.Alike, f.mark_eq, ih]
  | move a e ih => intro s t; simp only [Plan.map, World.Alike, f.act_eq, ih]

/-- Translated plans settle a question about the image exactly when the originals settle
its pullback. -/
theorem settles_iff (f : Map W V) (P : Set S) (Q : S' → S' → Prop) (e : Plan A) :
    V.SettlesOrigin (f.st '' P) Q (e.map f.ch) ↔
      W.SettlesOrigin P (fun s t => Q (f.st s) (f.st t)) e := by
  simp only [World.SettlesOrigin, Set.forall_mem_image, f.alike]

end Map

/-! ### Separating worlds -/

/-- Two repeatable, commuting filters on four situations. -/
def Filters : World (Fin 4) Bool where
  mark := ![false, true, true, true]
  act b := if b then ![0, 0, 0, 3] else ![0, 0, 2, 0]

theorem filters_commute (a b : Bool) (s : Fin 4) :
    Filters.act a (Filters.act b s) = Filters.act b (Filters.act a s) := by
  revert a b s; decide

theorem filters_repeatable (a : Bool) (s : Fin 4) :
    Filters.act a (Filters.act a s) = Filters.act a s := by
  revert a s; decide

theorem filters_reduced (s t : Fin 4) (h : Filters.Same s t) : s = t := by
  have h0 := h []
  have h1 := h [true]
  have h2 := h [false]
  clear h; revert h0 h1 h2; revert s t; decide

/-- The order theorem's separation: the present is settleable, the origin is not, although
every single separation about the origin is. -/
theorem filters_origin_unsettleable : ¬ Filters.Settleable Filters.Which := by
  rintro ⟨e, he⟩
  obtain ⟨s, -, t, -, hne, hst⟩ := Filters.no_run_of_merging {1, 2, 3}
    ⟨1, by simp, 2, by simp, by decide⟩
    (by simp [Filters]) (by
      intro a; cases a
      · exact ⟨1, by simp, 3, by simp, by decide, by decide⟩
      · exact ⟨1, by simp, 2, by simp, by decide, by decide⟩) e
  exact he s trivial t trivial hst fun h => hne (filters_reduced s t h)

theorem filters_present_settleable : ∃ e, Filters.SettlesPresent Set.univ Filters.Which e :=
  Filters.present_settleable _

/-- What would change `b` have shown? -/
def Would (b : Bool) (s t : Fin 4) : Prop :=
  Filters.mark (Filters.act b s) ≠ Filters.mark (Filters.act b t)

theorem would_settleable (b : Bool) : Filters.Settleable (Would b) :=
  ⟨.move b (.look fun _ => .stop), fun _ _ _ _ h hq => hq h.1⟩

theorem would_both_unsettleable :
    ¬ Filters.Settleable fun s t => Would true s t ∨ Would false s t := by
  rintro ⟨e, he⟩
  obtain ⟨s, hs, t, ht, hne, hst⟩ := Filters.no_run_of_merging {1, 2, 3}
    ⟨1, by simp, 2, by simp, by decide⟩
    (by simp [Filters]) (by
      intro a; cases a
      · exact ⟨1, by simp, 3, by simp, by decide, by decide⟩
      · exact ⟨1, by simp, 2, by simp, by decide, by decide⟩) e
  refine he s trivial t trivial hst ?_
  clear hst he
  revert hs ht hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Would]
  revert s t; decide

theorem would_both_supposable :
    Filters.Supposable fun s t => Would true s t ∨ Would false s t :=
  World.Supposable.or _ ((would_settleable true).supposable) ((would_settleable false).supposable)

/-- No world whatever, on the same situations, with any changes and any mark, has as its
supposition-settled questions the run-settled questions of `Filters`. -/
theorem runs_not_suppositions {B : Type v} :
    ¬ ∃ V : World (Fin 4) B, ∀ Q, V.Supposable Q ↔ Filters.Settleable Q := by
  rintro ⟨V, hV⟩
  exact would_both_unsettleable ((hV _).1
    (World.Supposable.or _ ((hV _).2 (would_settleable true)) ((hV _).2 (would_settleable false))))

/-- Conversely, on finite carriers, a one-change world realises every supposition family. -/
theorem suppositions_are_runs [Finite S] (V : World S A) :
    ∃ W : World S Unit, ∀ Q, W.Settleable Q ↔ V.Supposable Q := by
  classical
  let σ : Setoid S := ⟨V.Same, World.Same.refl V, World.Same.symm, World.Same.trans⟩
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨⟨fun _ => true, fun _ s => s⟩, fun Q =>
      ⟨fun _ => ⟨[], fun s => isEmptyElim s⟩, fun _ => ⟨.stop, fun s => isEmptyElim s⟩⟩⟩
  have : Nonempty (Quotient σ) := ⟨Quotient.mk σ hS.some⟩
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Quotient σ)
  have : NeZero n := ⟨by rintro rfl; exact (f (Quotient.mk σ hS.some)).elim0⟩
  let c : S → Fin n := fun s => f (Quotient.mk σ s)
  let W : World S Unit := ⟨fun s => decide (c s = 0), fun _ s => (f.symm (c s + 1)).out⟩
  have hc : ∀ u s, c (W.act u s) = c s + 1 := by intro u s; simp [c, W]
  have hgo : ∀ (w : List Unit) s t, c s = c t → c (W.go w s) = c (W.go w t) := by
    intro w
    induction w with
    | nil => intro s t h; exact h
    | cons a w ih => intro s t h; exact ih _ _ (by rw [hc, hc, h])
  have hrep : ∀ (k : ℕ) s, c (W.go (List.replicate k ()) s) = c s + Fin.ofNat n k := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
        intro s
        rw [List.replicate_succ, World.go_cons, ih, hc, add_assoc]
        congr 1
        ext; simp [Fin.val_add, add_comm]
  have hsame : ∀ s t, W.Same s t ↔ V.Same s t := by
    intro s t
    have hcV : c s = c t ↔ V.Same s t :=
      ⟨fun h => Quotient.exact (f.injective h), fun h => congrArg f (Quotient.sound h)⟩
    rw [← hcV]
    constructor
    · intro h
      have := h (List.replicate (-(c s)).val ())
      simp only [W, decide_eq_decide] at this
      change c (W.go _ s) = 0 ↔ c (W.go _ t) = 0 at this
      rw [hrep, hrep] at this
      have e : Fin.ofNat n (-(c s)).val = -(c s) := by ext; simp
      rw [e] at this
      have h2 := this.1 (by simp)
      exact (add_neg_eq_zero.1 h2).symm
    · intro h w
      simp only [W, decide_eq_decide]
      change c (W.go w s) = 0 ↔ c (W.go w t) = 0
      rw [hgo w s t h]
  refine ⟨W, fun Q => ?_⟩
  rw [V.supposable_iff_fair]
  constructor
  · rintro ⟨e, he⟩ s t hq hs
    exact W.fair_of_settlesOrigin he s t hq ((hsame s t).2 hs)
  · intro h
    obtain ⟨e, he⟩ := W.origin_of_single
    exact ⟨e, he.mono W subset_rfl fun s t hq hs => h s t hq ((hsame s t).1 hs)⟩

/-- A mark that says less than identity: one step of delay. -/
def Delay : World (Fin 3) Unit := ⟨![false, false, true], fun _ => ![0, 2, 2]⟩

theorem delay_identity_order :
    ¬ ∀ s t, Delay.mark s = Delay.mark t ↔ Delay.Same s t := by
  rw [← World.identity_first_iff]
  intro h
  exact absurd (h () 0 1 rfl) (by decide)

/-- A settled answer about the present may expire: marks agree now, not after a change. -/
theorem present_expires :
    let Q := fun s t => Delay.mark s ≠ Delay.mark t
    Delay.Fair Q ∧ Delay.SettlesPresent {0, 1} Q .stop ∧
      ¬ Delay.SettlesPresent {0, 1} Q (Plan.seq .stop (.move () .stop)) := by
  refine ⟨fun s t h hs => h (hs []), ?_, fun h => ?_⟩
  · intro s hs t ht h
    clear h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, World.fin, not_not] at *
    revert hs ht; revert s t; decide
  · exact h 0 (by simp) 1 (by simp) trivial (by decide)

/-- Finiteness matters: a countdown whose situations are pairwise separable but which no run
settles, about origin or present. -/
def Countdown : World ℕ Unit := ⟨fun n => decide (n = 0), fun _ n => n - 1⟩

theorem countdown_unsettled (e : Plan Unit) :
    ¬ Countdown.SettlesPresent Set.univ Countdown.Which e := by
  have key : ∀ e : Plan Unit, ∃ N d, ∀ m, N ≤ m → d ≤ m ∧ Countdown.fin e m = m - d ∧
      ∀ m', N ≤ m' → Countdown.Alike e m m' := by
    intro e
    induction e with
    | stop => exact ⟨0, 0, fun m _ => ⟨Nat.zero_le _, rfl, fun _ _ => trivial⟩⟩
    | look k ih =>
        obtain ⟨N, d, h⟩ := ih false
        refine ⟨N + 1, d, fun m hm => ?_⟩
        have hf : ∀ m, N + 1 ≤ m → Countdown.mark m = false := by
          intro m hm; simp [Countdown]; omega
        obtain ⟨h1, h2, h3⟩ := h m (by omega)
        refine ⟨h1, by simp only [World.fin, hf m hm]; exact h2, fun m' hm' =>
          ⟨by rw [hf m hm, hf m' hm'], by rw [hf m hm]; exact h3 m' (by omega)⟩⟩
    | move a e ih =>
        obtain ⟨N, d, h⟩ := ih
        refine ⟨N + 1, d + 1, fun m hm => ?_⟩
        obtain ⟨h1, h2, h3⟩ := h (m - 1) (by omega)
        refine ⟨by omega, ?_, fun m' hm' => h3 (m' - 1) (by omega)⟩
        change Countdown.fin e (m - 1) = _
        rw [h2]; omega
  have hgo : ∀ k n, Countdown.go (List.replicate k ()) n = n - k := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih =>
        intro n
        rw [List.replicate_succ, World.go_cons, ih]
        change n - 1 - k = _
        omega
  obtain ⟨N, d, h⟩ := key e
  obtain ⟨h1, h2, h3⟩ := h N le_rfl
  obtain ⟨-, h2', -⟩ := h (N + 1) (by omega)
  intro H
  refine H N trivial (N + 1) trivial (h3 _ (by omega)) fun hs => ?_
  have := hs (List.replicate (N - d) ())
  rw [hgo, hgo, h2, h2'] at this
  simp only [Countdown, decide_eq_decide] at this
  omega

/-! ### What demands cannot say -/

/-- A condition on sets of possibilities is a demand for distinctions iff it is decided on
pairs. -/
theorem demand_iff_pairs (F : Set S → Prop) :
    (∃ Q : S → S → Prop, ∀ P, F P ↔ ∀ s ∈ P, ∀ t ∈ P, ¬ Q s t) ↔
      ∀ P, F P ↔ ∀ s ∈ P, ∀ t ∈ P, F {s, t} := by
  constructor
  · rintro ⟨Q, hQ⟩ P
    rw [hQ P]
    constructor
    · intro h s hs t ht
      rw [hQ]
      rintro x (rfl | rfl) y (rfl | rfl) <;> exact h _ (by assumption) _ (by assumption)
    · intro h s hs t ht
      exact (hQ _).1 (h s hs t ht) s (by simp) t (by simp)
  · intro h
    exact ⟨fun s t => ¬ F {s, t}, fun P => by rw [h P]; simp only [not_not]⟩

/-- "Name one situation that is not the case", among three, is no demand for distinctions. -/
theorem alternatives_not_demand :
    ¬ ∃ Q : Fin 3 → Fin 3 → Prop, ∀ P : Set (Fin 3),
      (∃ i, i ∉ P) ↔ ∀ s ∈ P, ∀ t ∈ P, ¬ Q s t := by
  rw [demand_iff_pairs (fun P : Set (Fin 3) => ∃ i, i ∉ P)]
  intro h
  obtain ⟨i, hi⟩ := (h Set.univ).2 (by
    intro s _ t _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert s t; decide)
  exact hi trivial

end Begin

#print axioms Begin.World.present_settleable
#print axioms Begin.World.present_all_fair
#print axioms Begin.World.origin_of_single
#print axioms Begin.World.origin_iff_present
#print axioms Begin.World.origin_of_lossless
#print axioms Begin.World.lossless_of_injective
#print axioms Begin.World.conj_iff_which
#print axioms Begin.World.SettlesOrigin.seq
#print axioms Begin.World.SettlesPresent.which_seq
#print axioms Begin.World.supposable_iff_fair
#print axioms Begin.World.identity_first_iff
#print axioms Begin.World.same_greatest
#print axioms Begin.Map.settles_iff
#print axioms Begin.filters_commute
#print axioms Begin.filters_repeatable
#print axioms Begin.filters_reduced
#print axioms Begin.filters_origin_unsettleable
#print axioms Begin.would_both_unsettleable
#print axioms Begin.would_both_supposable
#print axioms Begin.runs_not_suppositions
#print axioms Begin.suppositions_are_runs
#print axioms Begin.delay_identity_order
#print axioms Begin.present_expires
#print axioms Begin.countdown_unsettled
#print axioms Begin.demand_iff_pairs
#print axioms Begin.alternatives_not_demand
