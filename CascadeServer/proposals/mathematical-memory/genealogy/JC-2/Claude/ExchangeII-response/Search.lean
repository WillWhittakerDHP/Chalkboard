import Conduct
import Mathlib
/-! The search Codex asked for: an executable policy, found exactly when `Ranks.win` holds. -/
set_option autoImplicit false
namespace Search
open Conduct
variable {W E O : Type}
/-- Stop with a final word, or probe and go on from the reading. -/
inductive Policy (E O : Type) | stop (w : List E) | probe (e : E) (k : O → Policy E O)
/-- Follow a policy from a world: where it ends, and how many probes were made. -/
def Policy.run (m : Machine W E O) : Policy E O → W → W × ℕ
  | .stop w, x => (w.foldl (fun y e => m.act e y) x, 0)
  | .probe e k, x => let r := (k (m.mark (m.act e x))).run m (m.act e x); (r.1, r.2 + 1)

variable [DecidableEq W] (m : Machine W E O)
def img (e : E) (s : Finset W) : Finset W := s.image (m.act e)
def imgs (w : List E) (s : Finset W) : Finset W := w.foldl (fun t e => img m e t) s
def firstSome {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: l => (f a).orElse fun _ => firstSome f l
theorem firstSome_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α}, (firstSome f l).isSome ↔ ∃ a ∈ l, (f a).isSome
  | [] => by simp [firstSome]
  | a :: l => by cases h : f a <;> simp [firstSome, h, firstSome_isSome (l := l)]
theorem firstSome_mem {α β : Type} {f : α → Option β} {b : β} : ∀ {l : List α}, firstSome f l = some b → ∃ a ∈ l, f a = some b
  | [], h => by simp [firstSome] at h
  | a :: l, h => by
    cases h' : f a with
    | some c => simp [firstSome, h'] at h; exact ⟨a, by simp, h ▸ h'⟩
    | none => simp [firstSome, h'] at h; obtain ⟨c, hc, k⟩ := firstSome_mem h; exact ⟨c, by simp [hc], k⟩

variable [DecidablePred m.viable] (es : List E)
/-- A word of length at most `n` that brings all of `s` into viability. -/
def word : ℕ → Finset W → Option (List E)
  | 0, s => if ∀ x ∈ s, m.viable x then some [] else none
  | n + 1, s => if ∀ x ∈ s, m.viable x then some [] else firstSome (fun e => (word n (img m e s)).map (e :: ·)) es

omit [DecidablePred m.viable] in
theorem mem_imgs (w : List E) : ∀ (s : Finset W) (y : W), y ∈ imgs m w s ↔ ∃ x ∈ s, w.foldl (fun y e => m.act e y) x = y := by
  induction w with
  | nil => simp [imgs]
  | cons e w ih => intro s y; simp only [imgs, List.foldl_cons] at ih ⊢; rw [ih]; simp [img]
def Good (s : Finset W) : Prop := ∀ x ∈ s, m.viable x
theorem word_sound : ∀ (n : ℕ) (s : Finset W) (w : List E), word m es n s = some w → ∀ x ∈ s, works m x w
  | 0, s, w, h => by
    simp only [word] at h; split at h <;> simp at h; subst h; assumption
  | n + 1, s, w, h => by
    simp only [word] at h; split at h
    · simp at h; subst h; assumption
    · obtain ⟨e, -, h⟩ := firstSome_mem h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      intro x hx
      exact word_sound n _ v hv (m.act e x) (Finset.mem_image_of_mem _ hx)
theorem word_complete (hes : ∀ e, e ∈ es) : ∀ (n : ℕ) (s : Finset W) (w : List E), w.length ≤ n → Good m (imgs m w s) → (word m es n s).isSome
  | n, s, [], _, h => by have h' : ∀ x ∈ s, m.viable x := h; cases n <;> rw [word, ite_eq_left h'] <;> rfl
  | 0, s, e :: w, hl, _ => by simp at hl
  | n + 1, s, e :: w, hl, h => by
    simp only [word]; split
    · rfl
    · exact firstSome_isSome.2 ⟨e, hes e, by simpa using word_complete hes n (img m e s) w (by simpa using hl) h⟩
omit [DecidablePred m.viable] in
/-- A shortest word never repeats an image, so fewer than `2 ^ |W|` letters are enough. -/
theorem short [Fintype W] (s : Finset W) (h : ∃ w, Good m (imgs m w s)) : ∃ w : List E, w.length < 2 ^ Fintype.card W ∧ Good m (imgs m w s) := by
  classical
  obtain ⟨w, hw, hmin⟩ : ∃ w, Good m (imgs m w s) ∧ ∀ v, Good m (imgs m v s) → w.length ≤ v.length := by
    let P : ℕ → Prop := fun n => ∃ w : List E, w.length = n ∧ Good m (imgs m w s)
    have hP : ∃ n, P n := h.elim fun w hw => ⟨_, w, rfl, hw⟩
    obtain ⟨w, hl, hw⟩ := Nat.find_spec hP
    exact ⟨w, hw, fun v hv => hl ▸ Nat.find_min' hP ⟨v, rfl, hv⟩⟩
  refine ⟨w, ?_, hw⟩
  have app (u v : List E) (t : Finset W) : imgs m (u ++ v) t = imgs m v (imgs m u t) := List.foldl_append
  let f : Fin (w.length + 1) → Finset W := fun i => imgs m (w.take i) s
  have key : ∀ i j : Fin (w.length + 1), i < j → f i ≠ f j := fun i j hij e => by
    have : Good m (imgs m (w.take i ++ w.drop j) s) := by
      rw [app]; change Good m (imgs m _ (f i)); rw [e]; change Good m (imgs m _ (imgs m _ s))
      rwa [← app, List.take_append_drop]
    have := hmin _ this
    simp at this; omega
  have inj : Function.Injective f := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (key i j h), h, absurd e.symm (key j i h)]
  have := Fintype.card_le_of_injective f inj
  simpa using this

variable [Fintype W] [DecidableEq O]
def br (s : Finset W) (e : E) (o : O) : Finset W := (img m e s).filter fun y => m.mark y = o
/-- The search: at most `n` probes. -/
def search : ℕ → Finset W → Option (Policy E O)
  | 0, s => (word m es (2 ^ Fintype.card W) s).map .stop
  | n + 1, s => ((word m es (2 ^ Fintype.card W) s).map .stop).orElse fun _ =>
      firstSome (fun e => if ∀ y ∈ img m e s, (search n (br m s e (m.mark y))).isSome
        then some (.probe e fun o => (search n (br m s e o)).getD (.stop [])) else none) es

omit [DecidablePred m.viable] [Fintype W] in
theorem branch_iff (s : Finset W) (e : E) (o : O) : branch m (· ∈ s) e o = (· ∈ br m s e o) := by
  funext y; simp only [branch, br, img, Finset.mem_filter, Finset.mem_image, eq_iff_iff]
  constructor
  · rintro ⟨x, hx, rfl, h⟩; exact ⟨⟨x, hx, rfl⟩, h⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, rfl, h⟩
omit [DecidableEq O] in
theorem ready_iff (hes : ∀ e, e ∈ es) (s : Finset W) : ready m (· ∈ s) ↔ (word m es (2 ^ Fintype.card W) s).isSome := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, hl, hv⟩ := short m s ⟨w, fun y hy => by obtain ⟨x, hx, rfl⟩ := (mem_imgs m w s y).1 hy; exact hw x hx⟩
    exact word_complete m es hes _ s v hl.le hv
  · intro h; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    exact ⟨w, word_sound m es _ s w hw⟩

/-- **Found exactly when a plan of that depth exists.** -/
theorem search_iff (hes : ∀ e, e ∈ es) : ∀ (n : ℕ) (s : Finset W), (search m es n s).isSome ↔ Ranks.win (reduce m) (ready m) n (· ∈ s)
  | 0, s => by simp only [search, Ranks.win, Option.isSome_map]; exact (ready_iff m es hes s).symm
  | n + 1, s => by
    have mono : ∀ (n : ℕ) (t : W → Prop), ready m t → Ranks.win (reduce m) (ready m) n t := fun n => by
      induction n with
      | zero => exact fun _ h => h
      | succ n ih => exact fun t h => .inl (ih t h)
    have up : Ranks.win (reduce m) (ready m) n (· ∈ s) → ready m (· ∈ s) ∨ ∃ U, reduce m (· ∈ s) U ∧ ∀ u, U u → Ranks.win (reduce m) (ready m) n u := by
      have gen : ∀ (n : ℕ) (t : W → Prop), Ranks.win (reduce m) (ready m) n t → ready m t ∨ ∃ U, reduce m t U ∧ ∀ u, U u → Ranks.win (reduce m) (ready m) n u := by
        intro n
        induction n with
        | zero => exact fun _ h => .inl h
        | succ n ih =>
          rintro t (h | ⟨U, hU, h⟩)
          · exact (ih t h).imp_right fun ⟨U, hU, h⟩ => ⟨U, hU, fun u hu => .inl (h u hu)⟩
          · exact .inr ⟨U, hU, fun u hu => .inl (h u hu)⟩
      exact gen n _
    have step : Ranks.win (reduce m) (ready m) (n+1) (· ∈ s) ↔ ready m (· ∈ s) ∨ ∃ e, ∀ y ∈ img m e s, (search m es n (br m s e (m.mark y))).isSome := by
      constructor
      · intro h
        refine (show _ ∨ _ from h).elim up .inr |>.imp_right ?_
        rintro ⟨U, ⟨e, hU⟩, h⟩
        refine ⟨e, fun y hy => (search_iff hes n _).2 ?_⟩
        rw [← branch_iff]
        exact h _ ((hU _).2 ⟨⟨_, rfl⟩, y, by rw [branch_iff]; simp [br, hy]⟩)
      · rintro (h | ⟨e, h⟩)
        · exact .inl (mono n _ h)
        · refine .inr ⟨fun t => (∃ o, t = branch m (· ∈ s) e o) ∧ ∃ x, t x, ⟨e, fun _ => Iff.rfl⟩, ?_⟩
          rintro _ ⟨⟨o, rfl⟩, y, hy⟩
          rw [branch_iff] at hy ⊢
          have hy' := Finset.mem_filter.1 hy
          exact hy'.2 ▸ (search_iff hes n _).1 (h y hy'.1)
    rw [step, ready_iff m es hes s]
    simp only [search]
    cases hw : word m es (2 ^ Fintype.card W) s with
    | some w => simp
    | none =>
      simp only [Option.map_none, Option.orElse_none, firstSome_isSome, Option.isSome_none, Bool.false_eq_true, false_or]
      exact ⟨fun ⟨e, _, h⟩ => ⟨e, by by_contra k; simp [k] at h⟩, fun ⟨e, h⟩ => ⟨e, hes e, by simp only [ite_eq_left h, Option.isSome_some]⟩⟩

/-- **What it returns works:** from every world of `s`, it ends viable after at most `n` probes. -/
theorem search_sound : ∀ (n : ℕ) (s : Finset W) (p : Policy E O), search m es n s = some p → ∀ x ∈ s, m.viable (p.run m x).1 ∧ (p.run m x).2 ≤ n
  | 0, s, p, h, x, hx => by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨word_sound m es _ s w hw x hx, le_rfl⟩
  | n + 1, s, p, h, x, hx => by
    simp only [search] at h
    cases hw : word m es (2 ^ Fintype.card W) s with
    | some w => rw [hw] at h; simp at h; subst h; exact ⟨word_sound m es _ s w hw x hx, Nat.zero_le _⟩
    | none =>
      rw [hw] at h; simp only [Option.map_none, Option.orElse_none] at h
      obtain ⟨e, -, h⟩ := firstSome_mem h
      split at h
      · next k =>
        simp at h; subst h
        have hy := Finset.mem_image_of_mem (m.act e) hx
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (k _ hy)
        have := search_sound n _ q hq (m.act e x) (by simp [br, img]; exact ⟨x, hx, rfl⟩)
        simp only [Policy.run, hq, Option.getD_some]
        exact ⟨this.1, by omega⟩
      · simp at h

/-- Codex's example: no probe is not enough, one is. -/
instance : DecidablePred flip.viable := fun x => inferInstanceAs (Decidable (x = true))
theorem flip_needs_one : (search flip [()] 0 Finset.univ).isSome = false ∧ (search flip [()] 1 Finset.univ).isSome = true := by decide
end Search
#print axioms Search.search_iff
#print axioms Search.search_sound
#print axioms Search.flip_needs_one
