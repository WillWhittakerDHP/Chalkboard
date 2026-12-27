import Evidence
import C1

/-! # X2: C4 examined against C1.  A: its prediction.  B: translations that keep finiteness.  C: records of adaptive
inquiries.  `Evidence` is C4's file and `C1` is C1's `Main.lean`, both unchanged and compiled into `dep/`. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Small
variable {X E O Y Z G V : Type*}

/-! ## A. The prediction -/

/-- One act performed on every state of a family. -/
def step (T : Acts X E O) (e : E) (W : Set (Set X)) : Set (Set X) := {U | ∃ V ∈ W, ∃ o, U = post T e o V}

theorem Fixed.of_mem {T : Acts X E O} {I : Set (Set X)} {S : Set X} (ho : ∀ e, Open T e S)
    (hS : ∀ e o, ∀ U ⊆ S, post T e o U ⊆ S) (hI : ∀ e o, ∀ U ∈ I, post T e o U ∈ I) :
    ∀ (w : List E) {U : Set X}, U ⊆ S → U ∈ I → Fixed T I w U
  | [], _, _, h => h
  | e :: w, U, hU, h => ⟨fun x hx => ho e x (hU hx), fun o => Fixed.of_mem ho hS hI w (hS e o U hU) (hI e o U h)⟩

/-- **C4's prediction, for acts that are never blocked.**  Readings may be noisy; effects are functions of the
situation.  `E` and `O` may be infinite. -/
theorem lists_suffice {T : Acts X E O} (eff : E → X → X) (hT : ∀ e x o x', T e x o x' → x' = eff e x)
    {I : Set (Set X)} (hD : Down I) (hI : ∀ e o, ∀ U ∈ I, post T e o U ∈ I)
    {S : Set X} (hf : S.Finite) (ho : ∀ e, Open T e S) (hS : ∀ e, ∀ x ∈ S, eff e x ∈ S) :
    Win T I S ↔ ∃ w, Fixed T I w S := by
  refine ⟨fun hw => ?_, fun ⟨w, h⟩ => h.win⟩
  have sub (e : E) (o : O) (U : Set X) : post T e o U ⊆ eff e '' U := by
    rintro x' ⟨x, hx, h⟩; exact ⟨x, hx, (hT _ _ _ _ h).symm⟩
  have hSp : ∀ e o, ∀ U ⊆ S, post T e o U ⊆ S := by
    intro e o U hU x' hx'
    obtain ⟨x, hx, rfl⟩ := sub e o U hx'
    exact hS e x (hU hx)
  -- all states with fewer than `n` situations, by one list
  have main : ∀ n, ∃ w, ∀ U ⊆ S, U.ncard < n → Fixed T I w U := by
    intro n
    induction n with
    | zero => exact ⟨[], fun U _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ihn =>
      obtain ⟨w₀, hw₀⟩ := ihn
      have done (W : Set (Set X)) (hW : ∀ U ∈ W, U ⊆ S ∧ U.ncard ≤ n) (h : ∀ U ∈ W, U.ncard = n → U ∈ I) :
          ∃ w, ∀ U ∈ W, Fixed T I w U := by
        refine ⟨w₀, fun U hU => ?_⟩
        obtain h1 | h1 := (hW U hU).2.lt_or_eq
        · exact hw₀ U (hW U hU).1 h1
        · exact Fixed.of_mem ho hSp hI w₀ (hW U hU).1 (h U hU h1)
      -- `B` lists the unsettled states of full size
      have key : ∀ k, ∀ B : Finset (Set X), B.card ≤ k → (∀ U ∈ B, U ⊆ S) → ∀ W : Set (Set X),
          (∀ U ∈ W, U ⊆ S ∧ U.ncard ≤ n) → (∀ U ∈ W, U.ncard = n → U ∉ I → U ∈ B) →
          ∃ w, ∀ U ∈ W, Fixed T I w U := by
        classical
        intro k
        induction k with
        | zero =>
          intro B hB _ W hW h
          refine done W hW fun U hU hn => ?_
          by_contra hc
          have := h U hU hn hc
          rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hB)] at this
          simp at this
        | succ k ihk =>
          have inner : ∀ U, Win T I U → U ⊆ S → ∀ B : Finset (Set X), B.card ≤ k → (∀ U ∈ B, U ⊆ S) →
              ∀ W : Set (Set X), (∀ U ∈ W, U ⊆ S ∧ U.ncard ≤ n) →
              (∀ V ∈ W, V.ncard = n → V ∉ I → V = U ∨ V ∈ B) → ∃ w, ∀ U ∈ W, Fixed T I w U := by
            intro U hU
            induction hU with
            | now h =>
              intro _ B hB hBS W hW hc
              refine ihk B hB hBS W hW fun V hV hn hVI => (hc V hV hn hVI).resolve_left ?_
              rintro rfl; exact hVI h
            | @ask U e hoU _ ih =>
              intro hUS B hB hBS W hW hc
              have hW' : ∀ V ∈ step T e W, V ⊆ S ∧ V.ncard ≤ n := by
                rintro _ ⟨V, hV, o, rfl⟩
                have hVf := hf.subset (hW V hV).1
                exact ⟨hSp e o V (hW V hV).1, (Set.ncard_le_ncard (sub e o V) (hVf.image _)).trans
                  ((Set.ncard_image_le hVf).trans (hW V hV).2)⟩
              have hB' : (B.image fun V => eff e '' V).card ≤ k := Finset.card_image_le.trans hB
              have hBS' : ∀ V ∈ B.image fun V => eff e '' V, V ⊆ S := by
                intro V hV
                obtain ⟨V, h, rfl⟩ := Finset.mem_image.1 hV
                rintro _ ⟨x, hx, rfl⟩; exact hS e x (hBS V h hx)
              -- a full-size unsettled state comes, whole, from one
              have whole : ∀ V ∈ W, ∀ o, (post T e o V).ncard = n → post T e o V ∉ I →
                  post T e o V = eff e '' V ∧ (V = U ∨ V ∈ B) := by
                intro V hV o hn hVI
                have hVf := hf.subset (hW V hV).1
                have h1 := Set.ncard_image_le (f := eff e) hVf
                have h2 := (hW V hV).2
                have h3 := Set.ncard_le_ncard (sub e o V) (hVf.image _)
                exact ⟨Set.eq_of_subset_of_ncard_le (sub e o V) (by omega) (hVf.image _),
                  hc V hV (by omega) fun h => hVI (hI e o V h)⟩
              have fin : (∃ w, ∀ V ∈ step T e W, Fixed T I w V) → ∃ w, ∀ V ∈ W, Fixed T I w V := by
                rintro ⟨w, h⟩
                exact ⟨e :: w, fun V hV => ⟨fun x hx => ho e x ((hW V hV).1 hx), fun o => h _ ⟨V, hV, o, rfl⟩⟩⟩
              refine fin ?_
              by_cases hx : ∃ o, post T e o U = eff e '' U
              · obtain ⟨o, hx⟩ := hx
                refine ih o (hSp e o U hUS) _ hB' hBS' _ hW' ?_
                rintro _ ⟨V, hV, o', rfl⟩ hn hVI
                obtain ⟨h1, rfl | h2⟩ := whole V hV o' hn hVI
                · exact .inl (h1.trans hx.symm)
                · exact .inr (Finset.mem_image.2 ⟨V, h2, h1.symm⟩)
              · refine ihk _ hB' hBS' _ hW' ?_
                rintro _ ⟨V, hV, o', rfl⟩ hn hVI
                obtain ⟨h1, rfl | h2⟩ := whole V hV o' hn hVI
                · exact (hx ⟨o', h1⟩).elim
                · exact Finset.mem_image.2 ⟨V, h2, h1.symm⟩
          intro B hB hBS W hW hc
          obtain rfl | ⟨U, hU⟩ := B.eq_empty_or_nonempty
          · exact ihk ∅ (by simp) (by simp) W hW hc
          · refine inner U (hw.restrict hD (hBS U hU)) (hBS U hU) (B.erase U) ?_ ?_ W hW ?_
            · rw [Finset.card_erase_of_mem hU]; omega
            · exact fun V hV => hBS V (Finset.mem_of_mem_erase hV)
            · intro V hV hn hVI
              by_cases h : V = U
              · exact .inl h
              · exact .inr (Finset.mem_erase.2 ⟨h, hc V hV hn hVI⟩)
      have hsub : {U : Set X | U ⊆ S}.Finite := hf.finite_subsets
      obtain ⟨w, h⟩ := key _ hsub.toFinset le_rfl (fun U hU => by simpa using hU) {U | U ⊆ S ∧ U.ncard ≤ n}
        (fun U hU => hU) (fun U hU _ _ => by simpa using hU.1)
      exact ⟨w, fun U hU hn => h U ⟨hU, Nat.lt_succ_iff.1 hn⟩⟩
  obtain ⟨w, h⟩ := main (S.ncard + 1)
  exact ⟨w, h S subset_rfl (Nat.lt_succ_self _)⟩

/-- Noisy undisturbing tests, never blocked: on a finite state lists do as well as strategies, for every issue closed
under subsets. -/
theorem noisy_still_lists {T : Acts X E O} (hT : Still T) {I : Set (Set X)} (hD : Down I) {S : Set X}
    (hf : S.Finite) (ho : ∀ e, Open T e S) : Win T I S ↔ ∃ w, Fixed T I w S :=
  lists_suffice (fun _ x => x) hT hD (fun e o U hU => hD (hT.post_sub e o U) hU) hf ho fun _ _ h => h

/-- `effect_is_needed` without exactness: noisy undisturbing tests, never blocked, do not reproduce the lock either. -/
theorem effect_is_needed_noisy {X' E' O' : Type*} {T : Acts X' E' O'} (hT : Still T) {I : Set (Set X')} (hD : Down I)
    {S : Set X'} (hf : S.Finite) (ho : ∀ e, Open T e S) :
    ¬ ((Win T I S ↔ Win Cases.lock Cases.contents {x | x.2.2 = true}) ∧
      ((∃ w, Fixed T I w S) ↔ ∃ w, Fixed Cases.lock Cases.contents w {x | x.2.2 = true})) := fun ⟨h, h'⟩ =>
  let ⟨w, hw⟩ := h'.1 ((noisy_still_lists hT hD hf ho).1 (h.2 Cases.choosing_beats_lists.1))
  Cases.choosing_beats_lists.2 w hw

/-- A box with contents and a mode.  `none` reads the mode.  `some b` reads the contents and can only be performed in
mode `b`.  Nothing ever changes and nothing is noisy. -/
def gate : Acts (Bool × Bool) (Option Bool) Bool := fun e x o x' => x' = x ∧ match e with
  | none => o = x.2
  | some b => x.2 = b ∧ o = x.1

theorem gate_still : Still gate := fun _ _ _ _ h => h.1

/-- **Blocking alone makes choice necessary**: undisturbing, at most one outcome, four situations. -/
theorem blocking_needs_choice : Still gate ∧
    (∀ e x o₁ x₁ o₂ x₂, gate e x o₁ x₁ → gate e x o₂ x₂ → o₁ = o₂ ∧ x₁ = x₂) ∧
    Win gate (issue fun x z => x.1 = z) Set.univ ∧ ∀ w, ¬ Fixed gate (issue fun x z => x.1 = z) w Set.univ := by
  refine ⟨gate_still, ?_, ?_, fun w => ?_⟩
  · rintro (_ | b) x o₁ x₁ o₂ x₂ ⟨rfl, h⟩ ⟨rfl, h'⟩
    · exact ⟨h.trans h'.symm, rfl⟩
    · exact ⟨h.2.trans h'.2.symm, rfl⟩
  · refine .ask none (fun x _ => ⟨x.2, x, rfl, rfl⟩) fun m => .ask (some m) ?_ fun c => .now ⟨c, ?_⟩
    · rintro _ ⟨x, -, rfl, h⟩; exact ⟨_, _, rfl, h.symm, rfl⟩
    · rintro _ ⟨_, -, rfl, -, h⟩; exact h.symm
  · -- once a list tries a key it is blocked in the other mode; without keys the contents stay unknown
    suffices ∀ w : List (Option Bool), ∀ S : Bool → Set (Bool × Bool), (∀ m c, (c, m) ∈ S m) →
        ¬ ∀ m, Fixed gate (issue fun x z => x.1 = z) w (S m) from
      fun h => this w (fun _ => Set.univ) (fun _ _ => trivial) fun _ => h
    intro w
    induction w with
    | nil =>
      intro S hS h
      obtain ⟨z, hz⟩ := h true
      exact absurd ((hz _ (hS true true)).trans (hz _ (hS true false)).symm) (by simp)
    | cons e w ih =>
      intro S hS h
      cases e with
      | none => exact ih (fun m => post gate none m (S m)) (fun m c => ⟨_, hS m c, rfl, rfl⟩) fun m => (h m).2 m
      | some b =>
        obtain ⟨_, _, _, h1, _⟩ := (h (!b)).1 _ (hS (!b) true)
        cases b <;> cases h1

/-! ## B. Translations that keep finiteness -/

/-- Instead of the sealed list of readings, the situation carries only what those readings leave possible. -/
def knowing (T : Acts X E O) : Acts (X × Set X) E Unit :=
  fun e p _ p' => ∃ o, T e p.1 o p'.1 ∧ p'.2 = post T e o p.2
def known (I : Set (Set X)) : Set (Set (X × Set X)) := {U | ∀ p ∈ U, p.2 ∈ I}

/-- **Fixed lists by a finite translation**: `X × Set X` in place of `X × List O`. -/
theorem fixed_is_known (T : Acts X E O) (I : Set (Set X)) (h0 : ∅ ∈ I) (S : Set X) :
    (∃ w, Fixed T I w S) ↔ Win (knowing T) (known I) (S ×ˢ {S}) := by
  have key (U : Set (X × Set X)) (hU : ∀ p ∈ U, p.1 ∈ p.2 ∧ ∀ y ∈ p.2, (y, p.2) ∈ U) :
      (∃ w, ∀ p ∈ U, Fixed T I w p.2) ↔ Win (knowing T) (known I) U := by
    have next (U : Set (X × Set X)) (hU : ∀ p ∈ U, p.1 ∈ p.2 ∧ ∀ y ∈ p.2, (y, p.2) ∈ U) (e : E) :
        ∀ p ∈ post (knowing T) e () U, p.1 ∈ p.2 ∧ ∀ y ∈ p.2, (y, p.2) ∈ post (knowing T) e () U := by
      rintro ⟨x', K'⟩ ⟨⟨x, K⟩, hx, o, h, rfl⟩
      refine ⟨⟨x, (hU _ hx).1, h⟩, ?_⟩
      rintro y ⟨z, hz, hy⟩
      exact ⟨(z, K), (hU _ hx).2 z hz, o, hy, rfl⟩
    constructor
    · rintro ⟨w, hw⟩
      induction w generalizing U with
      | nil => exact .now hw
      | cons e w ih =>
        refine .ask e (fun p hp => ?_) fun _ => ih _ (next U hU e) ?_
        · obtain ⟨o, x', h⟩ := (hw p hp).1 p.1 (hU p hp).1
          exact ⟨(), (x', _), o, h, rfl⟩
        · rintro ⟨x', K'⟩ ⟨⟨x, K⟩, hx, o, h, rfl⟩
          exact (hw _ hx).2 o
    · intro w
      induction w with
      | now h => exact ⟨[], h⟩
      | @ask U e ho _ ih =>
        obtain ⟨w, hw⟩ := ih () (next U hU e)
        refine ⟨e :: w, fun p hp => ⟨fun y hy => ?_, fun o => ?_⟩⟩
        · obtain ⟨_, ⟨x', _⟩, o, h, -⟩ := ho _ ((hU p hp).2 y hy)
          exact ⟨o, x', h⟩
        · obtain h | ⟨x', x, hx, h⟩ := (post T e o p.2).eq_empty_or_nonempty
          · rw [h]; exact Fixed.of_empty h0 w
          · exact hw (x', post T e o p.2) ⟨(x, p.2), (hU p hp).2 x hx, o, h, rfl⟩
  rw [← key]
  · refine exists_congr fun w => ⟨fun h p hp => by rw [hp.2]; exact h, fun h => ?_⟩
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · exact Fixed.of_empty h0 w
    · exact h (x, S) ⟨hx, rfl⟩
  · rintro ⟨x, K⟩ ⟨hx, hK⟩
    cases hK
    exact ⟨hx, fun y hy => ⟨hy, rfl⟩⟩

section Oracle
open Classical
/-- The oracle's courses that run out after `n` acts: from then on every act is blocked. -/
def lasting (T : Acts X E O) (n : ℕ) : Set (ℕ → Turn X E O) :=
  {ω | (∀ i < n, Fits T (ω i)) ∧ ∀ i ≥ n, ω i = fun _ _ => none}

/-- The same acts `settled`, started from fewer courses, carry purse and oracle together. -/
theorem oracle_within (T : Acts X E O) (I : Set (Set X)) (h0 : ∅ ∈ I) (n : ℕ) (S : Set X) :
    WinIn T I n S ↔ Win settled {U | Prod.fst '' U ∈ I} (S ×ˢ lasting T n) := by
  obtain ⟨d, hd⟩ : ∃ d, Fits T d := by
    refine ⟨fun e x => if h : ∃ p : O × X, T e x p.1 p.2 then some h.choose else none, fun e x => ⟨?_, ?_⟩⟩
    · intro o x' h
      dsimp only at h
      split_ifs at h with h1
      have := h1.choose_spec
      rw [Option.some.inj h] at this; exact this
    · intro h o x' hT
      dsimp only at h
      rw [dite_eq_left ⟨(o, x'), hT⟩] at h; cases h
  have ex (n : ℕ) : (fun i => if i < n then d else fun _ _ => none) ∈ lasting T n :=
    ⟨fun i hi => by simpa [hi] using hd, fun i hi => by simp [Nat.not_lt.2 hi]⟩
  have fst (S : Set X) (n : ℕ) : Prod.fst '' (S ×ˢ lasting T n) = S := by
    ext x
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp.1, fun hx => ⟨(x, _), ⟨hx, ex n⟩, rfl⟩⟩
  have post_eq (e : E) (o : O) (n : ℕ) (S : Set X) : post settled e o (S ×ˢ lasting T (n + 1)) =
      post T e o S ×ˢ lasting T n := by
    ext ⟨x', ω'⟩
    constructor
    · rintro ⟨⟨x, ω⟩, ⟨hx, hω⟩, h1, h2⟩
      cases h2
      exact ⟨⟨x, hx, (hω.1 0 (Nat.succ_pos n) e x).1 _ _ h1⟩, fun i hi => hω.1 (i + 1) (Nat.succ_lt_succ hi),
        fun i hi => hω.2 (i + 1) (Nat.succ_le_succ hi)⟩
    · rintro ⟨⟨x, hx, hT⟩, hω⟩
      refine ⟨(x, fun n => n.casesOn (fun e' y => if e' = e ∧ y = x then some (o, x') else d e' y) ω'),
        ⟨hx, ?_, ?_⟩, by simp, rfl⟩
      · rintro (_ | i) hi
        · intro e' y
          change (∀ _ _, (if e' = e ∧ y = x then some (o, x') else d e' y) = _ → _) ∧
            ((if e' = e ∧ y = x then some (o, x') else d e' y) = _ → _)
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h
            exact ⟨fun _ _ h => by cases h; exact hT, fun h => by cases h⟩
          · exact hd e' y
        · exact hω.1 i (Nat.lt_of_succ_lt_succ hi)
      · rintro (_ | i) hi
        · exact absurd hi (by simp)
        · exact hω.2 i (Nat.le_of_succ_le_succ hi)
  have open_iff (e : E) (n : ℕ) (S : Set X) : Open settled e (S ×ˢ lasting T (n + 1)) ↔ Open T e S := by
    constructor
    · intro h x hx
      obtain ⟨o, p, h1, -⟩ := h (x, _) ⟨hx, ex (n + 1)⟩
      exact ⟨o, _, ((ex (n + 1)).1 0 (Nat.succ_pos n) e x).1 _ _ h1⟩
    · rintro h ⟨x, ω⟩ ⟨hx, hω⟩
      obtain ⟨o, x', hT⟩ := h x hx
      cases hc : ω 0 e x with
      | none => exact ((hω.1 0 (Nat.succ_pos n) e x).2 hc _ _ hT).elim
      | some p => exact ⟨p.1, (p.2, _), hc, rfl⟩
  constructor
  · intro w
    induction n generalizing S with
    | zero => exact .now (by rw [Set.mem_ofPred_eq, fst]; exact w)
    | succ n ih =>
      obtain h | ⟨e, ho, h⟩ := w
      · exact .now (by rw [Set.mem_ofPred_eq, fst]; exact h)
      · exact .ask e ((open_iff e n S).2 ho) fun o => post_eq e o n S ▸ ih _ (h o)
  · intro w
    generalize hU : S ×ˢ lasting T n = U at w
    induction w generalizing S n with
    | now h =>
      subst hU; rw [Set.mem_ofPred_eq, fst] at h
      cases n; exacts [h, .inl h]
    | ask e ho _ ih =>
      subst hU
      obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
      · exact WinIn.of_empty h0 n
      cases n with
      | zero =>
        obtain ⟨o, p, h, -⟩ := ho (x, _) ⟨hx, ex 0⟩
        simp at h
      | succ n => exact .inr ⟨e, (open_iff e n S).1 ho, fun o => ih o n _ (post_eq e o n S).symm⟩

theorem lasting_finite [Finite X] [Finite E] [Finite O] (T : Acts X E O) (n : ℕ) : (lasting T n).Finite := by
  have : Finite (Turn X E O) := by unfold Turn; infer_instance
  refine Set.Finite.of_finite_image (f := fun ω (i : Fin n) => ω i) (Set.toFinite _) ?_
  intro ω h ω' h' he
  funext i
  by_cases hi : i < n
  · exact congrFun he ⟨i, hi⟩
  · rw [h.2 i (not_lt.1 hi), h'.2 i (not_lt.1 hi)]

theorem win_iff_within {X E O : Type} [Fintype X] [Fintype E] [Fintype O] (T : Acts X E O) (I : Set (Set X))
    (S : Set X) : Win T I S ↔ WinIn T I (2 ^ Fintype.card X) S := by
  refine ⟨fun w => ?_, fun w => w.win⟩
  let T' : E → X → O → X → Bool := fun e x o x' => decide (T e x o x')
  let d : Finset X → Bool := fun F => decide ((F : Set X) ∈ I)
  have hT : acts T' = T := by funext e x o x'; simp [acts, T']
  have hd : goal d = I := by
    ext U
    exact ⟨by rintro ⟨F, h, rfl⟩; simpa [d] using h, fun h => ⟨U.toFinset, by simpa [d] using h, by simp⟩⟩
  have hS : (S.toFinset : Set X) = S := by simp
  rw [← hT, ← hd, ← hS] at w ⊢
  refine (V_iff T' d _ _).1 ?_
  by_contra hn
  have h1 := verdict_returns T' d le_rfl S.toFinset
  refine verdict_never T' d (fuel := 2 ^ Fintype.card X) (S := S.toFinset) ?_ w
  unfold verdict at h1 ⊢
  split_ifs at h1 ⊢ <;> simp_all

/-- **The oracle keeps finiteness when it runs out after `2 ^ |X|` acts**, and no verdict changes. -/
theorem oracle_finite {X E O : Type} [Fintype X] [Fintype E] [Fintype O] (T : Acts X E O) (I : Set (Set X))
    (h0 : ∅ ∈ I) (S : Set X) :
    (S ×ˢ lasting T (2 ^ Fintype.card X)).Finite ∧
      (Win T I S ↔ Win settled {U | Prod.fst '' U ∈ I} (S ×ˢ lasting T (2 ^ Fintype.card X))) :=
  ⟨(Set.toFinite S).prod (lasting_finite T _), (win_iff_within T I S).trans (oracle_within T I h0 _ S)⟩
end Oracle
end Small

namespace Small
variable {X E O Y Z G V Ω : Type*}

/-! ## C. The survival law -/

/-- What the readings `t` at the places `K` leave possible at `ω`. -/
def cell (t : G → Ω → V) (Γ : Set Ω) (K : Set G) (ω : Ω) : Set Ω := {ω' ∈ Γ | ∀ a ∈ K, t a ω' = t a ω}

/-- The sets of places whose readings at `ω` settle `I`. -/
def enough (t : G → Ω → V) (I : Set (Set Ω)) (Γ : Set Ω) (ω : Ω) : Set (Set G) := {K | cell t Γ K ω ∈ I}

theorem enough_upper (t : G → Ω → V) {I : Set (Set Ω)} (hI : Down I) (Γ : Set Ω) (ω : Ω) :
    IsUpperSet (enough t I Γ ω) := fun K K' h hK =>
  hI (S := cell t Γ K ω) (S' := cell t Γ K' ω) (fun _ hx => ⟨hx.1, fun a ha => hx.2 a (h ha)⟩) hK

/-- Losing the places `L` from `C`, when at each situation the reading of any set of places is that of a finite part. -/
theorem survives {t : G → Ω → V} {I : Set (Set Ω)} (hI : Down I) {Γ : Set Ω} {C : Set G}
    (hf : ∀ ω ∈ Γ, ∀ K ⊆ C, ∃ F ⊆ K, F.Finite ∧ cell t Γ F ω = cell t Γ K ω) (L : Set G) :
    (∀ ω ∈ Γ, cell t Γ (C \ L) ω ∈ I) ↔ ∀ ω ∈ Γ, ∃ P ∈ least (enough t I Γ ω) C, Disjoint P L := by
  refine forall₂_congr fun ω hω => ⟨fun h => ?_, ?_⟩
  · obtain ⟨F, hF, hfin, he⟩ := hf ω hω _ (Set.sdiff_subset (s := C) (t := L))
    have h' : F ∈ enough t I Γ ω := by change cell t Γ F ω ∈ I; rw [he]; exact h
    obtain ⟨P, hPF, hP⟩ := (mem_iff_least (enough_upper t hI Γ ω) hfin).1 h'
    exact ⟨P, ⟨fun a ha => (hF (hPF ha)).1, hP⟩, Set.disjoint_left.2 fun a ha => (hF (hPF ha)).2⟩
  · rintro ⟨P, ⟨hPC, hP⟩, hd⟩
    exact enough_upper t hI Γ ω (fun a ha => ⟨hPC ha, Set.disjoint_left.1 hd ha⟩) hP.prop

/-- The same with completeness assumed, as C1 assumes it, in place of finite parts. -/
theorem survives_complete {t : G → Ω → V} {I : Set (Set Ω)} (hI : Down I) {Γ : Set Ω} {C : Set G}
    (hc : ∀ ω ∈ Γ, ∀ K ⊆ C, K ∈ enough t I Γ ω → ∃ P ⊆ K, Minimal (· ∈ enough t I Γ ω) P) (L : Set G) :
    (∀ ω ∈ Γ, cell t Γ (C \ L) ω ∈ I) ↔ ∀ ω ∈ Γ, ∃ P ∈ least (enough t I Γ ω) C, Disjoint P L := by
  refine forall₂_congr fun ω hω => ⟨fun h => ?_, ?_⟩
  · obtain ⟨P, hP, hm⟩ := hc ω hω _ Set.sdiff_subset h
    exact ⟨P, ⟨fun a ha => (hP ha).1, hm⟩, Set.disjoint_left.2 fun a ha => (hP ha).2⟩
  · rintro ⟨P, ⟨hPC, hP⟩, hd⟩
    exact enough_upper t hI Γ ω (fun a ha => ⟨hPC ha, Set.disjoint_left.1 hd ha⟩) hP.prop

/-- The finite runs of a plan: start, what was done and read, end, reply. -/
def Runs (T : Acts X E O) : Plan E O Y → X → List (E × O) → X → Y → Prop
  | .stop y, x, h, x', y' => h = [] ∧ x' = x ∧ y' = y
  | .ask e k, x, h, x', y' => ∃ o x₁ h', h = (e, o) :: h' ∧ T e x o x₁ ∧ Runs T (k o) x₁ h' x' y'

/-- The runs of `p` from `S`, as situations. -/
def runs (T : Acts X E O) (p : Plan E O Y) (S : Set X) : Set (X × List (E × O) × X × Y) :=
  {ω | ω.1 ∈ S ∧ Runs T p ω.1 ω.2.1 ω.2.2.1 ω.2.2.2}

/-- A place in a record: at date `n`, which act was done (`true`) or what it read (`false`).  `none`: nothing done. -/
def part (a : ℕ × Bool) (h : List (E × O)) : Option (E ⊕ O) :=
  h[a.1]?.map fun p => if a.2 then .inl p.1 else .inr p.2

theorem part_eq_none {a : ℕ × Bool} {h : List (E × O)} : part a h = none ↔ h.length ≤ a.1 := by simp [part]

/-- Finitely many places of a finite record say what any set of places says, although silence is said at infinitely
many. -/
theorem part_finite (rec : Ω → List (E × O)) (Γ : Set Ω) (ω : Ω) (K : Set (ℕ × Bool)) :
    ∃ F ⊆ K, F.Finite ∧ cell (fun a ω => part a (rec ω)) Γ F ω = cell (fun a ω => part a (rec ω)) Γ K ω := by
  have fin (N : ℕ) : {a : ℕ × Bool | a.1 ≤ N}.Finite :=
    ((Set.finite_Iic N).prod (Set.toFinite (Set.univ : Set Bool))).subset fun a ha => ⟨ha, trivial⟩
  have anti {F K : Set (ℕ × Bool)} (h : F ⊆ K) :
      cell (fun a ω => part a (rec ω)) Γ K ω ⊆ cell (fun a ω => part a (rec ω)) Γ F ω :=
    fun _ hx => ⟨hx.1, fun a ha => hx.2 a (h ha)⟩
  by_cases hs : ∃ n, ∃ a ∈ K, a.1 = n ∧ (rec ω).length ≤ n
  · classical
    obtain ⟨a, haK, hn, hl⟩ := Nat.find_spec hs
    refine ⟨{b ∈ K | b.1 ≤ Nat.find hs}, fun _ h => h.1, (fin _).subset fun _ h => h.2, Set.Subset.antisymm ?_ (anti fun _ h => h.1)⟩
    rintro ω' ⟨hΓ, h⟩
    refine ⟨hΓ, fun b hb => ?_⟩
    by_cases hb' : b.1 ≤ Nat.find hs
    · exact h b ⟨hb, hb'⟩
    · have h1 := h a ⟨haK, hn.le⟩
      dsimp only at h1 ⊢
      rw [part_eq_none.2 (hn ▸ hl : (rec ω).length ≤ a.1), part_eq_none] at h1
      rw [part_eq_none.2 (by omega : (rec ω).length ≤ b.1), part_eq_none]; omega
  · push Not at hs
    exact ⟨K, subset_rfl, (fin (rec ω).length).subset fun a ha => (hs _ a ha rfl).le, rfl⟩

/-- **The survival law for records.**  For any acts, any plan or family of plans, any issue closed under subsets about
start, end, reply or course, and any loss of acts or readings: the issue stays settled iff at each run some smallest
sufficient set of places is untouched. -/
theorem record_survives (rec : Ω → List (E × O)) {I : Set (Set Ω)} (hI : Down I) (Γ : Set Ω) (L : Set (ℕ × Bool)) :
    (∀ ω ∈ Γ, cell (fun a ω => part a (rec ω)) Γ Lᶜ ω ∈ I) ↔
      ∀ ω ∈ Γ, ∃ P ∈ least (enough (fun a ω => part a (rec ω)) I Γ ω) Set.univ, Disjoint P L := by
  rw [← survives hI (fun ω _ K _ => part_finite rec Γ ω K) L]
  simp only [← Set.compl_eq_univ_sdiff]

/-- Every run of a right plan ends in an acceptable reply. -/
theorem good_runs {T : Acts X E O} {R : X → Y → Prop} {p : Plan E O Y} {S : Set X} (h : p.Good T R S) :
    ∀ ω ∈ runs T p S, R ω.2.2.1 ω.2.2.2 := by
  induction p generalizing S with
  | stop y =>
    rintro ⟨x, l, x', y'⟩ ⟨hx, hr⟩
    dsimp only at hx hr ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hr; exact h _ hx
  | ask e k ih =>
    rintro ⟨x, l, x', y'⟩ ⟨hx, o, x₁, h', rfl, hT, hr⟩
    exact ih o (h.2 o) (x₁, h', x', y') ⟨⟨x, hx, hT⟩, hr⟩

/-- **The choice of an act says only what the earlier readings said**: so it is evidence only when one of them is lost. -/
theorem choice_of_readings {T : Acts X E O} {p : Plan E O Y} {x₁ x₂ x₁' x₂' : X} {h₁ h₂ : List (E × O)} {y₁ y₂ : Y}
    (r₁ : Runs T p x₁ h₁ x₁' y₁) (r₂ : Runs T p x₂ h₂ x₂' y₂) (n : ℕ)
    (h : ∀ m < n, part (m, false) h₁ = part (m, false) h₂) : part (n, true) h₁ = part (n, true) h₂ := by
  induction p generalizing x₁ x₂ h₁ h₂ n with
  | stop y => rw [r₁.1, r₂.1]
  | ask e k ih =>
    obtain ⟨o, z, l, rfl, -, r₁⟩ := r₁
    obtain ⟨o', z', l', rfl, -, r₂⟩ := r₂
    cases n with
    | zero => simp [part]
    | succ n =>
      have h0 := h 0 (Nat.succ_pos n)
      obtain rfl : o = o' := by simpa [part] using h0
      simpa [part] using ih o r₁ r₂ n fun m hm => by simpa [part] using h (m + 1) (Nat.succ_lt_succ hm)

/-! ### What `replay` leaves out: which plan was followed -/

/-- The course agrees with the transcript where the transcript speaks. -/
def Agrees : List (Entry E O) → List (E × O) → Prop :=
  List.Forall₂ fun g a => g.1 = a.1 ∧ (g.2 = none ∨ g.2 = some a.2)

/-- **C4's `replay` is what is possible when the plan is not known.** -/
theorem replay_iff_some_plan (T : Acts X E O) (S : Set X) (h : List (Entry E O)) (x' : X) :
    x' ∈ replay T S h ↔ ∃ p : Plan E O Unit, ∃ ω ∈ runs T p S, Agrees h ω.2.1 ∧ ω.2.2.1 = x' := by
  constructor
  · intro hx
    refine ⟨h.foldr (fun g p => .ask g.1 fun _ => p) (.stop ()), ?_⟩
    induction h generalizing S with
    | nil => exact ⟨(x', [], x', ()), ⟨hx, rfl, rfl, rfl⟩, .nil, rfl⟩
    | cons g h ih =>
      obtain ⟨⟨x, l, x'', u⟩, ⟨⟨x₀, hx₀, hg⟩, hr⟩, ha, rfl⟩ := ih _ hx
      obtain ⟨e, _ | o⟩ := g
      · obtain ⟨o, hT⟩ := hg
        exact ⟨(x₀, (e, o) :: l, x'', u), ⟨hx₀, o, x, l, rfl, hT, hr⟩, .cons ⟨rfl, .inl rfl⟩ ha, rfl⟩
      · exact ⟨(x₀, (e, o) :: l, x'', u), ⟨hx₀, o, x, l, rfl, hg, hr⟩, .cons ⟨rfl, .inr rfl⟩ ha, rfl⟩
  · rintro ⟨p, ⟨x, l, x'', u⟩, ⟨hx, hr⟩, ha, rfl⟩
    dsimp only at hx hr ha ⊢
    induction ha generalizing S p x with
    | nil =>
      cases p with
      | stop y => exact hr.2.1 ▸ hx
      | ask e k => obtain ⟨_, _, _, h, -⟩ := hr; cases h
    | @cons g a h l hga _ ih =>
      cases p with
      | stop y => exact absurd hr.1 (by simp)
      | ask e k =>
        obtain ⟨o, x₁, h', he, hT, hr⟩ := hr
        cases he
        refine ih _ (k o) x₁ ⟨x, hx, ?_⟩ hr
        obtain ⟨e', r⟩ := g
        dsimp only at hga hT
        obtain ⟨rfl, rfl | rfl⟩ := hga
        exacts [⟨o, hT⟩, hT]

/-- The situation carries the plan; the one act is "go on", and what it reads is the act chosen and its reading. -/
def driven (T : Acts X E O) : Acts (X × Plan E O Y) Unit (E × O) :=
  fun _ q a q' => ∃ k, q.2 = .ask a.1 k ∧ q'.2 = k a.2 ∧ T a.1 q.1 a.2 q'.1

/-- **The plan is one more thing the situation can carry**: nothing primitive is needed for it. -/
theorem runs_iff_driven (T : Acts X E O) (p : Plan E O Y) (x x' : X) (h : List (E × O)) (y : Y) :
    Runs T p x h x' y ↔ (x', Plan.stop y) ∈ replay (driven T) {(x, p)} (h.map fun a => ((), some a)) := by
  have key (h : List (E × O)) : ∀ (S : Set (X × Plan E O Y)), (x', Plan.stop y) ∈
      replay (driven T) S (h.map fun a => ((), some a)) ↔ ∃ q ∈ S, Runs T q.2 q.1 h x' y := by
    induction h with
    | nil =>
      intro S
      constructor
      · exact fun h => ⟨_, h, rfl, rfl, rfl⟩
      · rintro ⟨⟨x, p⟩, hq, hr⟩
        cases p with
        | stop z => obtain ⟨-, rfl, rfl⟩ := hr; exact hq
        | ask e k => obtain ⟨_, _, _, h, -⟩ := hr; cases h
    | cons a h ih =>
      intro S
      refine (ih _).trans ⟨?_, ?_⟩
      · rintro ⟨⟨x₁, _⟩, ⟨⟨x, p⟩, hq, k, hp, rfl, hT⟩, hr⟩
        cases (show p = _ from hp)
        exact ⟨_, hq, a.2, x₁, h, rfl, hT, hr⟩
      · rintro ⟨⟨x, p⟩, hq, hr⟩
        cases p with
        | stop z => exact absurd hr.1 (by simp)
        | ask e k =>
          obtain ⟨o, x₁, h', he, hT, hr⟩ := hr
          cases he
          exact ⟨(x₁, k o), ⟨_, hq, k, rfl, rfl, hT⟩, hr⟩
  rw [key]; simp

/-! ### Fixed lists: C1's law returned -/

def preset : List E → Plan E O Unit
  | [] => .stop ()
  | e :: w => .ask e fun _ => preset w

theorem runs_preset (t : E → X → O) (w : List E) (x x' : X) (h : List (E × O)) (u : Unit) :
    Runs (reading t) (preset w) x h x' u ↔ h = w.map (fun e => (e, t e x)) ∧ x' = x := by
  induction w generalizing h with
  | nil => simp [preset, Runs]
  | cons e w ih =>
    constructor
    · rintro ⟨o, x₁, h', rfl, ⟨rfl, rfl⟩, hr⟩
      obtain ⟨rfl, rfl⟩ := (ih _).1 hr
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, _, rfl, ⟨rfl, rfl⟩, (ih _).2 ⟨rfl, rfl⟩⟩

/-- Every reading of a test in `L`, wherever it was made; the acts stay on record. -/
def losing (w : List E) (L : Set E) : Set (ℕ × Bool) := {a | a.2 = false ∧ ∃ e ∈ L, w[a.1]? = some e}

section Return
open Cascade.Choice.Transversal (Sufficient jointCell)
open _root_.Inquiry.Resolution (mentionSome)
open Cascade.Withdrawal (Grounds Resolving MinComplete)
variable {X ι O Y : Type}

/-- For a fixed list the acts on record say nothing: losing readings is losing tests. -/
theorem fixed_record_iff (R : X → Y → Prop) (t : ι → X → O) (w : List ι) (Γ : Set X) (L : Set ι) :
    (∀ ω ∈ runs (reading t) (preset w) Γ, cell (fun a ω => part a ω.2.1) (runs (reading t) (preset w) Γ)
        (losing w L)ᶜ ω ∈ issue fun ω y => R ω.1 y) ↔
      Sufficient (mentionSome R) t ({i | i ∈ w} \ L) Γ := by
  have mem (x : X) (hx : x ∈ Γ) : (x, w.map (fun e => (e, t e x)), x, ()) ∈ runs (reading t) (preset w) Γ :=
    ⟨hx, (runs_preset ..).2 ⟨rfl, rfl⟩⟩
  have same (x x' : X) : (∀ a ∈ (losing w L)ᶜ, part a (w.map fun e => (e, t e x')) = part a (w.map fun e => (e, t e x)))
      ↔ ∀ i ∈ {i | i ∈ w} \ L, t i x' = t i x := by
    constructor
    · rintro h i ⟨hi, hL⟩
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
      have := h (n, false) (by rintro ⟨-, e, he, hw⟩; rw [List.getElem?_eq_getElem hn] at hw; cases hw; exact hL he)
      simpa [part, List.getElem?_eq_getElem hn] using this
    · rintro h ⟨n, b⟩ ha
      cases hw : w[n]? with
      | none => simp [part, hw]
      | some i =>
        cases b with
        | true => simp [part, hw]
        | false =>
          have := h i ⟨List.mem_of_getElem? hw, fun hL => ha ⟨rfl, i, hL, hw⟩⟩
          simp [part, hw, this]
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h _ (mem x hx)
    exact ⟨y, fun x' hx' => hy _ ⟨mem x' hx'.1, (same x x').2 hx'.2⟩⟩
  · rintro h ⟨x, l, x₁, u⟩ ⟨hx, hr⟩
    dsimp only at hx hr
    obtain ⟨rfl, rfl⟩ := (runs_preset ..).1 hr
    obtain ⟨y, hy⟩ := h _ hx
    refine ⟨y, ?_⟩
    rintro ⟨x', l', x₁', u'⟩ ⟨⟨hx', hr'⟩, h'⟩
    dsimp only at hx' hr' h'
    obtain ⟨rfl, rfl⟩ := (runs_preset ..).1 hr'
    exact hy _ ⟨hx', (same _ _).1 h'⟩

theorem minimal_iff_isGround {α : Type} (U : Set (Set α)) (P : Set α) :
    Minimal (· ∈ U) P ↔ Cascade.Withdrawal.IsGround U P := by
  rw [minimal_iff]
  exact ⟨fun h => ⟨h.1, fun Q hQP hQ => hQP.ne (h.2 hQ hQP.subset).symm⟩,
    fun h => ⟨h.1, fun Q hQ hQP => by_contra fun hn => h.2 Q (hQP.ssubset_of_ne (Ne.symm hn)) hQ⟩⟩

/-- `C1.sufficient_sdiff_iff`, word for word, from C4's `least` and the general law; tests are the places. -/
theorem c1_law (R : X → Y → Prop) (t : ι → X → O) {J : Set ι} {Γ : Set X}
    (hJ : ∀ x ∈ Γ, MinComplete (Resolving R Γ (C1.facts t x)) J) (L : Set ι) :
    Sufficient (mentionSome R) t (J \ L) Γ ↔
      ∀ x ∈ Γ, ∃ S ∈ Grounds (Resolving R Γ (C1.facts t x)) J, Disjoint S L :=
  (survives_complete (t := t) (issue_down R) (Γ := Γ) (C := J) (fun x hx K hK h =>
    (hJ x hx K hK h).imp fun P hP => ⟨hP.1, (minimal_iff_isGround _ P).2 hP.2⟩) L).trans <|
    forall₂_congr fun x _ => exists_congr fun P => and_congr_left fun _ => and_congr_right fun _ =>
      minimal_iff_isGround _ P

/-- The law for records and the law for tests, at a fixed list, have the same content. -/
theorem fixed_grounds_iff (R : X → Y → Prop) (t : ι → X → O) (w : List ι) (Γ : Set X) (L : Set ι) :
    (∀ ω ∈ runs (reading t) (preset w) Γ, ∃ P ∈ least (enough (fun a ω => part a ω.2.1)
        (issue fun ω y => R ω.1 y) (runs (reading t) (preset w) Γ) ω) Set.univ, Disjoint P (losing w L)) ↔
      ∀ x ∈ Γ, ∃ S ∈ Grounds (Resolving R Γ (C1.facts t x)) {i | i ∈ w}, Disjoint S L := by
  rw [← record_survives (fun ω : X × List (ι × O) × X × Unit => ω.2.1) (issue_down _), fixed_record_iff,
    c1_law R t fun _ _ => Cascade.Withdrawal.minComplete_of_finite _ (List.finite_toSet w)]
end Return

/-! ### C1's strategy, explained -/
namespace ChoiceSpeaks
open C1.ChoiceSpeaks (S t)

/-- C1's strategy as a plan. -/
def plan : Plan (Fin 3) Bool Bool := .ask 0 fun a => .ask (if a then 1 else 2) fun _ => .stop a

theorem runs_plan (ω : S × List (Fin 3 × Bool) × S × Bool) : ω ∈ runs (reading t) plan Set.univ ↔
    ω = (ω.1, [(0, ω.1.1), (if ω.1.1 then 1 else 2, t (if ω.1.1 then 1 else 2) ω.1)], ω.1, ω.1.1) := by
  constructor
  · obtain ⟨x, l, x', y⟩ := ω
    rintro ⟨-, hr⟩
    dsimp only at hr ⊢
    obtain ⟨o, x₁, h', rfl, ⟨rfl, rfl⟩, o', x₂, h'', rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hr; rfl
  · intro h
    have : (ω.1, [(0, ω.1.1), (if ω.1.1 then 1 else 2, t (if ω.1.1 then 1 else 2) ω.1)], ω.1, ω.1.1) ∈
        runs (reading t) plan Set.univ :=
      ⟨trivial, _, _, _, rfl, ⟨rfl, rfl⟩, _, _, _, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    rwa [← h] at this

/-- **`choice_is_evidence` explained.**  At every run "which act came second" is by itself a smallest sufficient set of
places; so by `record_survives` the first reading can be lost, indeed every reading.  `replay`, which does not know the
plan, leaves both answers. -/
theorem explained :
    (∀ ω ∈ runs (reading t) plan Set.univ, {(1, true)} ∈ least (enough (fun a ω => part a ω.2.1)
      (issue fun ω y => ω.1.1 = y) (runs (reading t) plan Set.univ) ω) Set.univ) ∧
    (∀ ω ∈ runs (reading t) plan Set.univ, cell (fun a ω => part a ω.2.1) (runs (reading t) plan Set.univ)
      {a | a.2 = false}ᶜ ω ∈ issue fun ω y => ω.1.1 = y) ∧
    ∀ b c a : Bool, (∃ x ∈ replay (reading t) Set.univ [(0, none), (if b then 1 else 2, some c)], x.1 = a) := by
  have one : ∀ ω ∈ runs (reading t) plan Set.univ, {(1, true)} ∈ least (enough (fun a ω => part a ω.2.1)
      (issue fun ω y => ω.1.1 = y) (runs (reading t) plan Set.univ) ω) Set.univ := by
    intro ω hω
    refine ⟨Set.subset_univ _, ⟨ω.1.1, ?_⟩, fun Q hQ hQP => ?_⟩
    · rintro ω' ⟨hω', h⟩
      have := h (1, true) rfl
      dsimp only at this
      rw [(runs_plan ω).1 hω, (runs_plan ω').1 hω'] at this
      revert this
      cases ω.1.1 <;> cases ω'.1.1 <;> simp [part]
    · obtain rfl | rfl := Set.subset_singleton_iff_eq.1 hQP
      · obtain ⟨y, hy⟩ := hQ
        have h (a : Bool) : a = y := hy ((a, false, false), [(0, a), (if a then 1 else 2,
          t (if a then 1 else 2) (a, false, false))], (a, false, false), a) ⟨(runs_plan _).2 rfl, fun _ h => h.elim⟩
        exact absurd ((h true).trans (h false).symm) (by simp)
      · exact subset_rfl
  refine ⟨one, ?_, ?_⟩
  · exact (record_survives (fun ω : S × List (Fin 3 × Bool) × S × Bool => ω.2.1) (issue_down _) _ _).2
      fun ω hω => ⟨_, one ω hω, by simp⟩
  · intro b c a
    refine ⟨(a, c, c), ⟨(a, c, c), ⟨(a, c, c), trivial, _, rfl, rfl⟩, ?_, rfl⟩, rfl⟩
    cases b <;> rfl
end ChoiceSpeaks

end Small

#print axioms Small.lists_suffice
#print axioms Small.noisy_still_lists
#print axioms Small.effect_is_needed_noisy
#print axioms Small.blocking_needs_choice
#print axioms Small.fixed_is_known
#print axioms Small.oracle_within
#print axioms Small.win_iff_within
#print axioms Small.oracle_finite
#print axioms Small.survives
#print axioms Small.survives_complete
#print axioms Small.part_finite
#print axioms Small.record_survives
#print axioms Small.good_runs
#print axioms Small.choice_of_readings
#print axioms Small.replay_iff_some_plan
#print axioms Small.runs_iff_driven
#print axioms Small.fixed_record_iff
#print axioms Small.c1_law
#print axioms Small.fixed_grounds_iff
#print axioms Small.ChoiceSpeaks.explained
