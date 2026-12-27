import Mathlib

/-! Commitments form a meet-semilattice `L` (`c ≤ x`: whoever stands at `c` is committed to `x`).
An act is any map `L → L`. No question, response or acceptability is assumed. -/

namespace N3
open Classical
set_option linter.unusedSectionVars false

/-! ## 1. Content, occurrence, force -/
section Force
variable {L O : Type*} [SemilatticeInf L] [OrderTop L]

/-- assertion of `a` -/
def say (a : L) : L → L := fun c => c ⊓ a

/-- Two occurrences of one content, one asserted, one quoted: force is no function of content. -/
theorem force_not_of_content (κ : O → L) (act : O → L → L) (o o' : O)
    (same : κ o = κ o') (h : act o = say (κ o)) (h' : act o' = id) (nt : κ o ≠ ⊤) :
    ¬ ∃ r : L → L → L, ∀ i, act i = r (κ i) := by
  rintro ⟨r, hr⟩
  have e : act o = act o' := by rw [hr, hr, same]
  have := congrFun (h.symm.trans (e.trans h')) ⊤
  exact nt (by simpa [say] using this)

/-- `f` behaves as an assertion on everything from `c` on. -/
def Quiet (f : L → L) (c : L) : Prop := ∀ y ≤ c, f y = f c ⊓ y

/-- Learning `x` before acting differs from learning it after. -/
def Redirects (f : L → L) (c x : L) : Prop := f (c ⊓ x) ≠ f c ⊓ x

theorem quiet_down {f : L → L} {c d : L} (h : Quiet f c) (hd : d ≤ c) : Quiet f d := by
  intro y hy
  rw [h y (hy.trans hd), h d hd, inf_assoc, inf_eq_right.2 hy]

/-- For an act that never retracts, `Quiet` fails exactly where some content redirects. -/
theorem not_quiet_iff {f : L → L} (el : ∀ c, f c ≤ c) (c : L) :
    ¬ Quiet f c ↔ ∃ x, Redirects f c x := by
  constructor
  · intro h
    simp only [Quiet, not_forall] at h
    obtain ⟨y, hy, hne⟩ := h
    exact ⟨y, by rwa [Redirects, inf_eq_right.2 hy]⟩
  · rintro ⟨x, hx⟩ h
    apply hx
    rw [h (c ⊓ x) inf_le_left, ← inf_assoc, inf_eq_left.2 (el c)]

/-- The acts insensitive to order everywhere are exactly the assertions. -/
theorem quiet_top_iff (f : L → L) : Quiet f ⊤ ↔ ∃ a, f = say a := by
  constructor
  · intro h
    exact ⟨f ⊤, funext fun y => by rw [h y le_top, say, inf_comm]⟩
  · rintro ⟨a, rfl⟩ y _
    simp [say, inf_comm]
end Force

/-! ## 2. Supposing, asserting a conditional, acting under a condition -/
section Scripts
variable {L : Type*} [HeytingAlgebra L]

/-- act under a condition -/
noncomputable def whenA (p : L) (f : L → L) : L → L := fun c => if c ≤ p then f c else c
/-- suppose `p`, run `f`, discharge -/
def supposing (p : L) (f : L → L) : L → L := fun c => c ⊓ (p ⇨ f (c ⊓ p))

inductive Plain : (L → L) → Prop
  | say (a) : Plain (say a)
  | seq {f g} : Plain f → Plain g → Plain (g ∘ f)
  | sup (p) {f} : Plain f → Plain (supposing p f)

theorem supposing_say (p a : L) : supposing p (say a) = say (p ⇨ a) := by
  funext c
  simp only [supposing, say]
  apply le_antisymm
  · refine le_inf inf_le_left (le_himp_iff.2 ?_)
    have : c ⊓ (p ⇨ c ⊓ p ⊓ a) ⊓ p ≤ c ⊓ p ⊓ a := by
      rw [inf_assoc]; exact inf_le_right.trans himp_inf_le
    exact this.trans inf_le_right
  · refine le_inf inf_le_left (le_himp_iff.2 ?_)
    refine le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) ?_
    rw [inf_assoc]; exact inf_le_right.trans himp_inf_le

/-- Obstruction: assertion, sequence and supposition never leave the assertions. -/
theorem plain_is_say {f : L → L} (h : Plain f) : ∃ a, f = say a := by
  induction h with
  | say a => exact ⟨a, rfl⟩
  | seq _ _ hf hg =>
    obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg
    exact ⟨a ⊓ b, funext fun c => by simp [say, inf_assoc]⟩
  | sup p _ hf => obtain ⟨a, rfl⟩ := hf; exact ⟨_, supposing_say p a⟩

theorem plain_quiet {f : L → L} (h : Plain f) (c : L) : Quiet f c :=
  quiet_down ((quiet_top_iff f).2 (plain_is_say h)) le_top

/-- Acting under `p` is an assertion only in the two degenerate cases. -/
theorem when_is_say_iff (p a : L) : (∃ x, whenA p (say a) = say x) ↔ p = ⊤ ∨ p ≤ a := by
  constructor
  · rintro ⟨x, h⟩
    by_cases hp : p = ⊤
    · exact .inl hp
    · right
      have h1 := congrFun h ⊤
      have h2 := congrFun h p
      simp only [whenA, say, top_le_iff, hp, ite_false, le_refl, ite_true, top_inf_eq] at h1 h2
      rw [← h1, inf_top_eq] at h2
      exact inf_eq_left.1 h2
  · rintro (rfl | h)
    · exact ⟨a, funext fun c => by simp [whenA]⟩
    · refine ⟨⊤, funext fun c => ?_⟩
      by_cases hc : c ≤ p
      · simp [whenA, say, hc, hc.trans h]
      · simp [whenA, say, hc]

/-- Exactly which contents redirect an act under a condition. -/
theorem when_redirects_iff (p a c x : L) :
    Redirects (whenA p (say a)) c x ↔ ¬ c ≤ p ∧ c ⊓ x ≤ p ∧ ¬ c ⊓ x ≤ a := by
  unfold Redirects whenA say
  by_cases h1 : c ≤ p
  · have h2 : c ⊓ x ≤ p := inf_le_left.trans h1
    simp [h1, h2, inf_right_comm]
  · by_cases h2 : c ⊓ x ≤ p <;> simp [h1, h2]

/-- Supposing `p` and then acting under `p` is asserting the conditional. -/
theorem suppose_when (p a : L) : supposing p (whenA p (say a)) = say (p ⇨ a) := by
  rw [← supposing_say]
  funext c
  simp [supposing, whenA]

/-- The other nesting is only the conditional act. -/
theorem when_suppose (p a : L) : whenA p (supposing p (say a)) = whenA p (say a) := by
  funext c
  by_cases h : c ≤ p
  · simp only [whenA, h, ite_true, supposing_say, say]
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      calc c ⊓ (p ⇨ a) ≤ (p ⇨ a) ⊓ p := le_inf inf_le_right (inf_le_left.trans h)
        _ ≤ a := himp_inf_le
    · exact inf_le_inf_left _ le_himp
  · simp [whenA, h]

/-- The two nestings agree at `c` iff the condition is held or the conditional is. -/
theorem nesting_agree_iff (p a c : L) :
    supposing p (whenA p (say a)) c = whenA p (supposing p (say a)) c ↔ c ≤ p ∨ c ≤ p ⇨ a := by
  rw [suppose_when]
  by_cases h : c ≤ p
  · simp [whenA, h, supposing_say]
  · simp [whenA, h, say]
end Scripts

/-! ## 3. What an act asks -/
section Ask
variable {L : Type*} [HeytingAlgebra L]

inductive Script : (L → L) → Prop
  | say (a) : Script (say a)
  | seq {f g} : Script f → Script g → Script (g ∘ f)
  | sup (p) {f} : Script f → Script (supposing p f)
  | when (p) {f} : Script f → Script (whenA p f)

theorem script_elim {f : L → L} (h : Script f) : ∀ c, f c ≤ c := by
  induction h with
  | say a => exact fun c => inf_le_left
  | seq _ _ hf hg => exact fun c => (hg _).trans (hf c)
  | sup p _ _ => exact fun c => inf_le_left
  | when p _ hf =>
    intro c; by_cases h : c ≤ p
    · simpa [whenA, h] using hf c
    · simp [whenA, h]

theorem quiet_bot (f : L → L) (el : ∀ c, f c ≤ c) : Quiet f ⊥ := by
  intro y hy; rw [le_bot_iff.1 hy, inf_bot_eq]; exact le_bot_iff.1 (el ⊥)

/-- No act that never retracts can be left open by a complete commitment. -/
theorem quiet_atom {f : L → L} (el : ∀ c, f c ≤ c) {t : L} (ht : IsAtom t) : Quiet f t := by
  intro y hy
  rcases ht.le_iff.1 hy with rfl | rfl
  · rw [inf_bot_eq]; exact le_bot_iff.1 (el ⊥)
  · exact (inf_eq_left.2 (el y)).symm

/-- give up as soon as the commitment is under a member of the list -/
theorem exists_stop (l : List L) :
    ∃ f : L → L, Script f ∧ ∀ c, f c = if ∃ d ∈ l, c ≤ d then ⊥ else c := by
  induction l with
  | nil => exact ⟨say ⊤, .say _, fun c => by simp [say]⟩
  | cons d l ih =>
    obtain ⟨f, hf, e⟩ := ih
    refine ⟨f ∘ whenA d (say ⊥), .seq (.when d (.say _)) hf, fun c => ?_⟩
    by_cases h : c ≤ d
    · simp [whenA, say, h, e]
    · simp [whenA, h, e]

/-- Exact range: on finite `L`, the settling conditions of scripts are the down-closed sets
containing the absurd and every complete commitment. -/
theorem range_of_questions [Finite L] (D : Set L) :
    (∃ f : L → L, Script f ∧ ∀ c, c ∈ D ↔ Quiet f c) ↔
      IsLowerSet D ∧ ⊥ ∈ D ∧ ∀ t, IsAtom t → t ∈ D := by
  constructor
  · rintro ⟨f, hf, h⟩
    have el := script_elim hf
    exact ⟨fun a b hba ha => (h b).2 (quiet_down ((h a).1 ha) hba), (h _).2 (quiet_bot f el),
      fun t ht => (h t).2 (quiet_atom el ht)⟩
  · rintro ⟨low, bot, atm⟩
    obtain ⟨f, hf, e⟩ := exists_stop (Set.toFinite D).toFinset.toList
    have e' : ∀ c, f c = if c ∈ D then ⊥ else c := by
      intro c
      rw [e]
      refine if_congr ⟨?_, fun h => ⟨c, by simpa using h, le_rfl⟩⟩ rfl rfl
      rintro ⟨d, hd, hc⟩
      exact low hc (by simpa using hd)
    refine ⟨f, hf, fun c => ⟨fun hc y hy => ?_, fun q => ?_⟩⟩
    · simp [e', hc, low hy hc]
    · by_contra hc
      have cb : c ≠ ⊥ := fun h => hc (h ▸ bot)
      obtain ⟨t, ht, htc⟩ := (eq_bot_or_exists_atom_le c).resolve_left cb
      have := q t htc
      simp only [e', hc, atm t ht, ite_true, ite_false, inf_eq_right.2 htc] at this
      exact ht.1 this.symm
end Ask

section Rivals
variable {B : Type*} [BooleanAlgebra B]

/-- Where negation is classical and complete commitments exist, whatever settles an open act has
an incompatible rival that settles it too. -/
theorem rival_answer [IsAtomic B] {f : B → B} (el : ∀ c, f c ≤ c) {c m : B}
    (hc : ¬ Quiet f c) (hm : Quiet f m) :
    ∃ m', m' ≠ ⊥ ∧ m' ≤ c ∧ Quiet f m' ∧ m' ⊓ m = ⊥ := by
  have : c \ m ≠ ⊥ := fun h => hc (quiet_down hm (sdiff_eq_bot_iff.1 h))
  obtain ⟨t, ht, htc⟩ := (eq_bot_or_exists_atom_le (c \ m)).resolve_left this
  exact ⟨t, ht.1, htc.trans sdiff_le, quiet_atom el ht,
    (disjoint_sdiff_self_left.mono_left htc).eq_bot⟩

noncomputable def whether (p : B) : B → B := whenA pᶜ (say ⊥) ∘ whenA p (say ⊥)

theorem whether_eq (p c : B) : whether p c = if c ≤ p ∨ c ≤ pᶜ then ⊥ else c := by
  by_cases h : c ≤ p <;> by_cases h' : c ≤ pᶜ <;> simp [whether, whenA, say, h, h']

/-- "Whether `p`" is open at `c` exactly when judgement on `p` is suspended there. -/
theorem whether_open_iff (p c : B) : ¬ Quiet (whether p) c ↔ ¬ c ≤ p ∧ ¬ c ≤ pᶜ := by
  rw [← not_or, not_iff_not]
  constructor
  · intro q
    by_contra h
    have := q (c ⊓ p) inf_le_left
    rw [whether_eq, whether_eq, ite_eq_right h, ite_eq_left (.inl inf_le_right), ← inf_assoc, inf_idem] at this
    exact h (.inr (le_compl_iff_disjoint_right.2 (disjoint_iff.2 this.symm)))
  · intro h y hy
    rw [whether_eq, whether_eq, ite_eq_left h, ite_eq_left (h.imp hy.trans hy.trans), bot_inf_eq]

/-- Suspension leaves truth open both ways: falsity is not a status of the commitment. -/
theorem suspended_both [IsAtomic B] {p c : B} (h : ¬ c ≤ p) (h' : ¬ c ≤ pᶜ) :
    (∃ t, IsAtom t ∧ t ≤ c ∧ t ≤ p) ∧ ∃ t, IsAtom t ∧ t ≤ c ∧ t ≤ pᶜ := by
  have a : c ⊓ p ≠ ⊥ := fun e => h' (le_compl_iff_disjoint_right.2 (disjoint_iff.2 e))
  have b : c ⊓ pᶜ ≠ ⊥ := fun e => h (by
    simpa using le_compl_iff_disjoint_right.2 (disjoint_iff.2 e))
  obtain ⟨t, ht, k⟩ := (eq_bot_or_exists_atom_le _).resolve_left a
  obtain ⟨s, hs, j⟩ := (eq_bot_or_exists_atom_le _).resolve_left b
  exact ⟨⟨t, ht, le_inf_iff.1 k⟩, ⟨s, hs, le_inf_iff.1 j⟩⟩
end Rivals

/-- Without classical negation an open act may have a single best answer. -/
theorem lone_answer : ∃ f : Fin 3 → Fin 3, Script f ∧ ¬ Quiet f 2 ∧ Quiet f 1 ∧
    ∀ y, Quiet f y → y ≤ 1 := by
  have key : ∀ c : Fin 3, whenA 1 (say ⊥) c = if c ≤ 1 then 0 else c := by
    intro c; by_cases h : c ≤ 1
    · simp only [whenA, say, h, ite_true, inf_bot_eq]; rfl
    · simp [whenA, h]
  have n2 : ¬ Quiet (whenA (1 : Fin 3) (say ⊥)) 2 := by
    intro q; have := q 1 (by decide); rw [key, key] at this; revert this; decide
  refine ⟨_, .when 1 (.say ⊥), n2, ?_, ?_⟩
  · intro y hy; rw [key, key]; revert y; decide
  · intro y hy
    by_contra h
    have : y = 2 := by clear hy n2 key; revert h; revert y; decide
    exact n2 (this ▸ hy)

/-! ## 4. Failed presupposition against negative answer -/
section Presup
variable {L : Type*} [HeytingAlgebra L]

noncomputable def fork (p q a b : L) : L → L :=
  fun c => if c ≤ p then c ⊓ a else if c ≤ q then c ⊓ b else c

/-- If acts leave only commitments, "nothing is done from `x` on" confuses a failed condition
with a deed already done. -/
theorem fork_idle_iff (p q a b x : L) (hpq : p ⊓ q = ⊥) :
    (∀ y ≤ x, fork p q a b y = y) ↔ x ≤ (p ⇨ a) ⊓ (q ⇨ b) := by
  simp only [le_inf_iff, le_himp_iff]
  constructor
  · intro h
    refine ⟨by simpa [fork] using h (x ⊓ p) inf_le_left, ?_⟩
    have := h (x ⊓ q) inf_le_left
    by_cases k : x ⊓ q ≤ p
    · have : x ⊓ q ≤ ⊥ := hpq ▸ le_inf k inf_le_right
      exact this.trans bot_le
    · simpa [fork, k] using this
  · rintro ⟨h1, h2⟩ y hy
    by_cases k : y ≤ p
    · simpa [fork, k] using (le_inf hy k).trans h1
    · by_cases j : y ≤ q
      · simpa [fork, k, j] using (le_inf hy j).trans h2
      · simp [fork, k, j]

variable {E : Type*}
/-- A plan leaves a deed, or none, at each consistent commitment. -/
def Settled (d : L → Option E) (x : L) : Prop := ∀ y ≤ x, y ≠ ⊥ → d y = d x
def Idle (d : L → Option E) (x : L) : Prop := ∀ y ≤ x, y ≠ ⊥ → d y = none

noncomputable def plan1 (p : L) (a : E) : L → Option E := fun c => if c ≤ p then some a else none
noncomputable def plan2 (p q : L) (a b : E) : L → Option E :=
  fun c => if c ≤ p then some a else if c ≤ q then some b else none

theorem idle1_iff (p x : L) (a : E) : Idle (plan1 p a) x ↔ x ⊓ p = ⊥ := by
  constructor
  · intro h; by_contra k
    simpa [plan1] using h _ inf_le_left k
  · intro h y hy hb
    have : ¬ y ≤ p := fun k => hb (le_bot_iff.1 (h ▸ le_inf hy k))
    simp [plan1, this]

/-- The presupposition is computed from the plan: it is `p ⊔ q`. -/
theorem idle2_iff (p q x : L) (a b : E) : Idle (plan2 p q a b) x ↔ x ⊓ (p ⊔ q) = ⊥ := by
  rw [inf_sup_left, sup_eq_bot_iff]
  constructor
  · intro h
    constructor
    · by_contra k; simpa [plan2] using h _ inf_le_left k
    · by_contra k
      have := h _ inf_le_left k
      by_cases j : x ⊓ q ≤ p <;> simp [plan2, j] at this
  · rintro ⟨h1, h2⟩ y hy hb
    have k1 : ¬ y ≤ p := fun k => hb (le_bot_iff.1 (h1 ▸ le_inf hy k))
    have k2 : ¬ y ≤ q := fun k => hb (le_bot_iff.1 (h2 ▸ le_inf hy k))
    simp [plan2, k1, k2]

/-- A negative answer settles and is acted on; it is not idle. -/
theorem negative_answer (p q : L) (a b : E) (hpq : p ⊓ q = ⊥) (hq : q ≠ ⊥) :
    Settled (plan2 p q a b) q ∧ plan2 p q a b q = some b ∧ ¬ Idle (plan2 p q a b) q := by
  have k : ∀ y ≤ q, y ≠ ⊥ → plan2 p q a b y = some b := fun y hy hb => by
    have : ¬ y ≤ p := fun j => hb (le_bot_iff.1 (hpq ▸ le_inf j hy))
    simp [plan2, this, hy]
  exact ⟨fun y hy hb => (k y hy hb).trans (k q le_rfl hq).symm, k q le_rfl hq,
    fun h => by simpa [k q le_rfl hq] using h q le_rfl hq⟩

/-- Two plans with the same settling condition, told apart by the denial of `p`. -/
theorem same_settling_different_no {B : Type*} [BooleanAlgebra B] (p : B) (a b : E)
    (hp : pᶜ ≠ ⊥) :
    (∀ x, x ≠ ⊥ → (Settled (plan1 p a) x ↔ Settled (plan2 p pᶜ a b) x)) ∧
      Idle (plan1 p a) pᶜ ∧ ¬ Idle (plan2 p pᶜ a b) pᶜ := by
  refine ⟨fun x hx => ?_, (idle1_iff _ _ _).2 (by simp),
    (negative_answer p pᶜ a b (by simp) hp).2.2⟩
  have s1 : Settled (plan1 p a) x ↔ x ≤ p ∨ x ≤ pᶜ := by
    constructor
    · intro h; by_cases k : x ≤ p
      · exact .inl k
      · right; rw [le_compl_iff_disjoint_right, disjoint_iff]; by_contra j
        simpa [plan1, k] using h _ inf_le_left j
    · rintro (h | h) y hy hb
      · simp [plan1, h, hy.trans h]
      · have i := (idle1_iff p x a).2 (disjoint_iff.1 (le_compl_iff_disjoint_right.1 h))
        rw [i y hy hb, i x le_rfl hx]
  have s2 : Settled (plan2 p pᶜ a b) x ↔ x ≤ p ∨ x ≤ pᶜ := by
    constructor
    · intro h; by_contra k
      rw [not_or] at k
      have j : x ⊓ p ≠ ⊥ := fun e => k.2 (le_compl_iff_disjoint_right.2 (disjoint_iff.2 e))
      simpa [plan2, k.1, k.2] using h _ inf_le_left j
    · rintro (h | h) y hy hb
      · simp [plan2, h, hy.trans h]
      · have z : ∀ z ≤ pᶜ, z ≠ ⊥ → ¬ z ≤ p := fun z h1 h2 h3 =>
          h2 (le_bot_iff.1 (inf_compl_self p ▸ le_inf h3 h1))
        simp [plan2, z y (hy.trans h) hb, z x h hx, h, hy.trans h]
  rw [s1, s2]
end Presup

/-! ## 5. Bearers -/
section Bearers
variable {L A : Type*} [SemilatticeInf L]

noncomputable def by' (i : A) (f : L → L) (s : A → L) : A → L := Function.update s i (f (s i))

/-- What `j` asserts never redirects an act of another bearer `i`: a reply needs uptake. -/
theorem no_reply_without_uptake {i j : A} (h : i ≠ j) (f : L → L) (x : L) (s : A → L) :
    by' i f (by' j (say x) s) = by' j (say x) (by' i f s) := by
  simp only [by', Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h.symm _ _ _

/-- With uptake of `x` by `i`, order matters exactly when `x` redirects `i`'s act. -/
theorem uptake_redirects (i : A) (f : L → L) (x : L) (s : A → L) :
    by' i f (by' i (say x) s) ≠ by' i (say x) (by' i f s) ↔ Redirects f (s i) x := by
  simp only [by', Function.update_self, Function.update_idem, Redirects, say, ne_eq, not_iff_not]
  exact ⟨fun h => by simpa using congrFun h i, fun h => by rw [h]⟩
end Bearers

#print axioms force_not_of_content
#print axioms not_quiet_iff
#print axioms quiet_top_iff
#print axioms plain_quiet
#print axioms when_is_say_iff
#print axioms when_redirects_iff
#print axioms suppose_when
#print axioms when_suppose
#print axioms nesting_agree_iff
#print axioms range_of_questions
#print axioms rival_answer
#print axioms whether_open_iff
#print axioms suspended_both
#print axioms lone_answer
#print axioms fork_idle_iff
#print axioms idle1_iff
#print axioms idle2_iff
#print axioms negative_answer
#print axioms same_settling_different_no
#print axioms no_reply_without_uptake
#print axioms uptake_redirects
end N3
