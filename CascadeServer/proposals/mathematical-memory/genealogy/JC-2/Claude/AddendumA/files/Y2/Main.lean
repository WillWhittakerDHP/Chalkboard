import Y2N2
import Y2N3
import CascadeMemory.Inquiry.Issues.MentionSome
import CascadeMemory.Histories.Records.WithdrawnGrounds
import CascadeMemory.Inquiry.Attribution.InterventionEquivalence
import CascadeMemory.Withdrawal.SurvivalDepth
/-! Attack on N1, N2, N3, Y0 (part A) and attribution against openness (part B).
`Y2N2`, `Y2N3` are verbatim copies of the first attempts N2 and N3 under other module names. -/

set_option autoImplicit false
namespace Y2
open N3 (Quiet say whenA supposing Script)

/-! ## A0. One criterion: can an assertion reproduce what was done? -/

/-- `y j` is what had been learned, `r j` what the act then left.  Two occasions at a time suffice. -/
theorem assertible_iff {L J : Type*} [Order.Frame L] (y r : J → L) :
    (∃ a, ∀ j, r j = y j ⊓ a) ↔ (∀ j, r j ≤ y j) ∧ ∀ i j, y i ⊓ r j ≤ r i := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨fun j => by rw [h]; exact inf_le_left, fun i j => ?_⟩
    rw [h i, h j]; exact inf_le_inf_left _ inf_le_right
  · rintro ⟨h1, h2⟩
    refine ⟨⨆ j, r j, fun j => le_antisymm (le_inf (h1 j) (le_iSup r j)) ?_⟩
    rw [inf_iSup_eq]; exact iSup_le fun i => h2 j i

theorem quiet_iff_assertion {L : Type*} [SemilatticeInf L] {f : L → L} (c : L) :
    Quiet f c ↔ ∃ a, ∀ y ≤ c, f y = y ⊓ a := by
  constructor
  · exact fun h => ⟨f c, fun y hy => by rw [h y hy, inf_comm]⟩
  · rintro ⟨a, h⟩ y hy
    rw [h y hy, h c le_rfl, inf_right_comm, inf_eq_right.2 hy]

/-- N3's settling, as an instance of `assertible_iff`. -/
theorem quiet_iff_two {L : Type*} [Order.Frame L] {f : L → L} (el : ∀ c, f c ≤ c) (c : L) :
    Quiet f c ↔ ∀ y ≤ c, ∀ z ≤ c, y ⊓ f z ≤ f y := by
  rw [quiet_iff_assertion]
  have := assertible_iff (fun y : {y // y ≤ c} => y.1) (fun y => f y.1)
  simp only [Subtype.forall] at this
  rw [this]; exact ⟨fun h => h.2, fun h => ⟨fun y _ => el y, h⟩⟩

/-- What is done at the one commitment actually reached never shows openness. -/
theorem one_occasion_closed {L : Type*} [SemilatticeInf L] {f : L → L} (el : ∀ c, f c ≤ c) (c : L) :
    ∃ a, f c = say a c := ⟨f c, (inf_eq_right.2 (el c)).symm⟩

/-! ## A1. Y0 without situations -/

/-- A poset without minimal elements has a subset that is, with its complement, met below every element. -/
theorem split {P : Type*} [PartialOrder P] (h : ∀ x : P, ∃ y, y < x) :
    ∃ E : Set P, ∀ x, (∃ y ≤ x, y ∈ E) ∧ ∃ y ≤ x, y ∉ E := by
  classical
  let Fam : Set (Set (ℕ → P)) := {S | (∀ s ∈ S, StrictAnti s) ∧ ∀ s ∈ S, ∀ t ∈ S, ∀ m n, s m = t n → s = t}
  obtain ⟨S, hS⟩ : ∃ S, Maximal (· ∈ Fam) S := by
    refine zorn_subset Fam fun c hc ch => ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro s ⟨C, hC, hs⟩; exact (hc hC).1 s hs
    · rintro s ⟨C, hC, hs⟩ t ⟨D, hD, ht⟩ m n e
      rcases ch.total hC hD with k | k
      · exact (hc hD).2 s (k hs) t ht m n e
      · exact (hc hC).2 s hs t (k ht) m n e
  have cov : ∀ x, ∃ s ∈ S, ∃ n, s n ≤ x := by
    intro x
    by_contra hx
    push Not at hx
    choose d hd using h
    let u : ℕ → P := fun n => d^[n] x
    have us : ∀ n, u (n+1) < u n := fun n => by
      simp only [u, Function.iterate_succ_apply']; exact hd _
    have ua : StrictAnti u := strictAnti_nat_of_succ_lt us
    have ux : ∀ n, u n ≤ x := fun n => ua.antitone (Nat.zero_le n)
    have : insert u S ∈ Fam := by
      refine ⟨?_, ?_⟩
      · rintro s (rfl | hs)
        exacts [ua, hS.prop.1 s hs]
      · rintro s (rfl | hs) t (rfl | ht) m n e
        · rfl
        · exact absurd (e ▸ ux m) (hx t ht n)
        · exact absurd (e ▸ ux n) (hx s hs m)
        · exact hS.prop.2 s hs t ht m n e
    have hu : u ∈ S := hS.le_of_ge this (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hx u hu 0 (ux 0)
  refine ⟨{p | ∃ s ∈ S, ∃ n, s (2*n) = p}, fun x => ?_⟩
  obtain ⟨s, hs, n, hn⟩ := cov x
  have an := (hS.prop.1 s hs)
  refine ⟨⟨s (2*n), (an.antitone (by omega)).trans hn, s, hs, n, rfl⟩,
    ⟨s (2*n+1), (an.antitone (by omega)).trans hn, ?_⟩⟩
  rintro ⟨t, ht, m, e⟩
  have := hS.prop.2 t ht s hs _ _ e
  subst this
  have := an.injective e
  omega

/-- No situations, no negation, no finiteness: the settling conditions of acts that never retract are the
lower sets containing the absurd and every complete commitment. -/
theorem settling_iff {L : Type*} [SemilatticeInf L] [OrderBot L] (D : Set L) :
    (∃ f : L → L, (∀ c, f c ≤ c) ∧ ∀ c, c ∈ D ↔ Quiet f c) ↔
      IsLowerSet D ∧ ⊥ ∈ D ∧ ∀ t, IsAtom t → t ∈ D := by
  classical
  constructor
  · rintro ⟨f, el, h⟩
    refine ⟨fun a b hba ha => (h b).2 ?_, (h _).2 ?_, fun t ht => (h t).2 ?_⟩
    · intro y hy; have q := (h a).1 ha
      rw [q y (hy.trans hba), q b hba, inf_assoc, inf_eq_right.2 hy]
    · intro y hy; rw [le_bot_iff.1 hy, inf_bot_eq]; exact le_bot_iff.1 (el ⊥)
    · intro y hy
      rcases ht.le_iff.1 hy with rfl | rfl
      · rw [inf_bot_eq]; exact le_bot_iff.1 (el ⊥)
      · exact (inf_eq_left.2 (el y)).symm
  · rintro ⟨low, bot, atm⟩
    let U : Set L := {c | c ∉ D ∧ ∀ y ≤ c, y ∈ D → y = ⊥}
    have ne : ∀ c ∉ D, c ≠ ⊥ := fun c hc e => hc (e ▸ bot)
    have Ud : ∀ x : U, ∃ y : U, y < x := by
      rintro ⟨c, hc, hc'⟩
      have : ¬ IsAtom c := fun h => hc (atm c h)
      rw [IsAtom] at this; push Not at this
      obtain ⟨b, hb, hb'⟩ := this (ne c hc)
      exact ⟨⟨b, fun h => hb' (hc' b hb.le h), fun y hy h => hc' y (hy.trans hb.le) h⟩, hb⟩
    obtain ⟨E, hE⟩ := split Ud
    let f : L → L := fun c => if c ∈ D ∨ ∃ h : c ∈ U, (⟨c, h⟩ : U) ∈ E then ⊥ else c
    refine ⟨f, fun c => ?_, fun c => ⟨fun hc y hy => ?_, fun q => ?_⟩⟩
    · dsimp only [f]; split
      exacts [bot_le, le_rfl]
    · simp [f, hc, low hy hc]
    · by_contra hc
      by_cases hU : c ∈ U
      · obtain ⟨⟨y, hy, yE⟩, ⟨z, hz, zE⟩⟩ := hE ⟨c, hU⟩
        have fy : f y = ⊥ := ite_eq_left (.inr ⟨y.2, yE⟩)
        have fz : f z = z := ite_eq_right (by rintro (h | ⟨_, h⟩); exacts [z.2.1 h, zE h])
        have q1 := q y hy
        have q2 := q z hz
        by_cases k : c ∈ D ∨ ∃ h : c ∈ U, (⟨c, h⟩ : U) ∈ E
        · have : f c = ⊥ := ite_eq_left k
          rw [this, fz, bot_inf_eq] at q2; exact ne _ z.2.1 q2
        · have : f c = c := ite_eq_right k
          rw [this, fy, inf_eq_right.2 (show (y : L) ≤ c from hy)] at q1; exact ne _ y.2.1 q1.symm
      · have : ∃ y ≤ c, y ∈ D ∧ y ≠ ⊥ := by
          by_contra h; push Not at h; exact hU ⟨hc, h⟩
        obtain ⟨y, hy, yD, yb⟩ := this
        have fc : f c = c := ite_eq_right (by rintro (h | ⟨h, _⟩); exacts [hc h, hU h])
        have fy : f y = ⊥ := ite_eq_left (.inl yD)
        have := q y hy
        rw [fc, fy, inf_eq_right.2 hy] at this; exact yb this.symm

/-! ## A2. Acts from N3's language, on any set of situations -/

/-- Finitely many distinctions `k`, and the act sees only which of them are still live. -/
def Coarse {W : Type} (f : Set W → Set W) : Prop :=
  ∃ (K : Type) (_ : Finite K) (k : W → K) (φ : Set K → Set K), ∀ c, f c = c ∩ k ⁻¹' φ (k '' c)

theorem script_coarse {W : Type} {f : Set W → Set W} (h : Script f) : Coarse f := by
  classical
  have im : ∀ {K : Type} (k : W → K) (c : Set W) (S : Set K), k '' (c ∩ k ⁻¹' S) = k '' c ∩ S :=
    fun k c S => Set.image_inter_preimage k c S
  induction h with
  | say a => exact ⟨Prop, inferInstance, (· ∈ a), fun _ => {True}, fun c => by ext w; simp [say]⟩
  | @seq f g _ _ hf hg =>
    obtain ⟨K, _, k, φ, h⟩ := hf
    obtain ⟨K', _, k', φ', h'⟩ := hg
    refine ⟨K × K', inferInstance, fun w => (k w, k' w), fun S =>
      {p | p.1 ∈ φ (Prod.fst '' S) ∧ p.2 ∈ φ' (Prod.snd '' (S ∩ {p | p.1 ∈ φ (Prod.fst '' S)}))}, fun c => ?_⟩
    have e1 : Prod.fst '' ((fun w => (k w, k' w)) '' c) = k '' c := by rw [Set.image_image]
    have e2 : Prod.snd '' ((fun w => (k w, k' w)) '' c ∩ {p | p.1 ∈ φ (k '' c)}) =
        k' '' (c ∩ k ⁻¹' φ (k '' c)) := by
      ext x; constructor
      · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hp⟩, rfl⟩; exact ⟨w, ⟨hw, hp⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hp⟩, rfl⟩; exact ⟨_, ⟨⟨w, hw, rfl⟩, hp⟩, rfl⟩
    simp only [Function.comp, e1, e2, h, h']
    ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  | @sup p f _ hf =>
    obtain ⟨K, _, k, φ, h⟩ := hf
    refine ⟨Prop × K, inferInstance, fun w => (w ∈ p, k w), fun S =>
      {q | q.1 → q.2 ∈ φ (Prod.snd '' (S ∩ {q | q.1}))}, fun c => ?_⟩
    have e : Prod.snd '' ((fun w => (w ∈ p, k w)) '' c ∩ {q | q.1}) = k '' (c ∩ p) := by
      ext x; constructor
      · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hp⟩, rfl⟩; exact ⟨w, ⟨hw, hp⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hp⟩, rfl⟩; exact ⟨_, ⟨⟨w, hw, rfl⟩, hp⟩, rfl⟩
    simp only [e, supposing, h, himp_eq]
    ext w; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  | @when p f _ hf =>
    obtain ⟨K, _, k, φ, h⟩ := hf
    refine ⟨Prop × K, inferInstance, fun w => (w ∈ p, k w), fun S =>
      {q | (∀ s ∈ S, s.1) → q.2 ∈ φ (Prod.snd '' S)}, fun c => ?_⟩
    have e : Prod.snd '' ((fun w => (w ∈ p, k w)) '' c) = k '' c := by rw [Set.image_image]
    simp only [e, whenA, Set.forall_mem_image]
    by_cases hc : c ≤ p
    · have hc' : ∀ ⦃x⦄, x ∈ c → x ∈ p := fun x hx => hc hx
      simp only [hc, ite_true, h]; ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b⟩ => ⟨a, fun _ => b⟩, fun ⟨a, b⟩ => ⟨a, b hc'⟩⟩
    · have hc' : ¬ ∀ ⦃x⦄, x ∈ c → x ∈ p := fun h => hc fun x hx => h hx
      simp only [hc, ite_false]; ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun a => ⟨a, fun b => (hc' b).elim⟩, fun a => a.1⟩

/-- A settling commitment may be widened to everything the act's constants do not separate from it. -/
theorem coarse_widen {W K : Type} {f : Set W → Set W} {k : W → K} {φ : Set K → Set K}
    (h : ∀ c, f c = c ∩ k ⁻¹' φ (k '' c)) {c : Set W} (q : Quiet f c) : Quiet f (k ⁻¹' (k '' c)) := by
  have sat : k '' (k ⁻¹' (k '' c)) = k '' c := by
    rw [Set.image_preimage_eq_inter_range]; exact Set.inter_eq_left.2 (Set.image_subset_range _ _)
  intro y hy
  have e : k '' (c ∩ k ⁻¹' (k '' y)) = k '' y := by
    rw [Set.image_inter_preimage]
    refine Set.inter_eq_right.2 ?_
    rintro _ ⟨w, hw, rfl⟩; exact hy hw
  have q' := q (c ∩ k ⁻¹' (k '' y)) Set.inter_subset_left
  rw [h, h c, e] at q'
  rw [h y, h (k ⁻¹' (k '' c)), sat]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  have agree : w ∈ y → (k w ∈ φ (k '' y) ↔ k w ∈ φ (k '' c)) := by
    intro hw
    obtain ⟨v, hv, hvw⟩ := hy hw
    have := Set.ext_iff.1 q' v
    have vy : k v ∈ k '' y := ⟨w, hw, hvw.symm⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, hv, vy, true_and, and_true] at this
    rwa [hvw] at this
  constructor
  · rintro ⟨hw, hp⟩; exact ⟨⟨hy hw, (agree hw).1 hp⟩, hw⟩
  · rintro ⟨⟨_, hp⟩, hw⟩; exact ⟨hw, (agree hw).2 hp⟩

/-- Exact range on any set of situations: the questions with finitely many answers that together exhaust it. -/
theorem script_range {W : Type} (D : Set (Set W)) :
    (∃ f : Set W → Set W, Script f ∧ ∀ c, c ∈ D ↔ Quiet f c) ↔
      ∃ F : Set (Set W), F.Finite ∧ F.Nonempty ∧ ⋃₀ F = Set.univ ∧ ∀ c, c ∈ D ↔ ∃ d ∈ F, c ⊆ d := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩
    have el := N3.script_elim hf
    obtain ⟨K, _, k, φ, hk⟩ := script_coarse hf
    refine ⟨{d | d ∈ D ∧ ∃ S : Set K, k ⁻¹' S = d}, ?_, ?_, ?_, fun c => ⟨fun hc => ?_, ?_⟩⟩
    · exact (Set.finite_range fun S : Set K => k ⁻¹' S).subset fun d hd => hd.2
    · exact ⟨∅, (h _).2 (N3.quiet_bot f el), ∅, rfl⟩
    · refine Set.eq_univ_of_forall fun w => ⟨_, ⟨(h _).2 (coarse_widen hk (N3.quiet_atom el
        (Set.isAtom_singleton w))), _, rfl⟩, ?_⟩
      exact ⟨w, rfl, rfl⟩
    · exact ⟨_, ⟨(h _).2 (coarse_widen hk ((h c).1 hc)), _, rfl⟩, Set.subset_preimage_image k c⟩
    · rintro ⟨d, ⟨hd, _⟩, hcd⟩; exact (h _).2 (N3.quiet_down ((h d).1 hd) hcd)
  · rintro ⟨F, fin, ⟨d₀, hd₀⟩, cov, hD⟩
    obtain ⟨f, hf, e⟩ := N3.exists_stop fin.toFinset.toList
    have e' : ∀ c, f c = if c ∈ D then ⊥ else c := fun c => by
      rw [e]; exact if_congr (by simp [hD]) rfl rfl
    have low : ∀ {a b}, a ∈ D → b ⊆ a → b ∈ D := fun {a b} ha hb => by
      obtain ⟨d, hd, k⟩ := (hD a).1 ha; exact (hD b).2 ⟨d, hd, hb.trans k⟩
    refine ⟨f, hf, fun c => ⟨fun hc y hy => by simp [e', hc, low hc hy], fun q => ?_⟩⟩
    by_contra hc
    obtain ⟨w, hw⟩ : c.Nonempty := Set.nonempty_iff_ne_empty.2 fun h =>
      hc ((hD c).2 ⟨d₀, hd₀, h ▸ Set.empty_subset _⟩)
    obtain ⟨d, hd, hwd⟩ : w ∈ ⋃₀ F := cov ▸ Set.mem_univ w
    have : ({w} : Set W) ∈ D := (hD _).2 ⟨d, hd, by simpa using hwd⟩
    have := q {w} (by simpa using hw)
    simp [e', hc, ‹({w} : Set W) ∈ D›, hw] at this

open _root_.Inquiry.Resolution in
/-- The same in the corpus's terms: finitely many acceptable answers, one at least in each situation. -/
theorem script_iff_finite_answers {W : Type} (I : Issue W) :
    (∃ f : Set W → Set W, Script f ∧ ∀ c, c ∈ I ↔ Quiet f c) ↔
      ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (R : W → A → Prop), (∀ w, ∃ a, R w a) ∧ I = mentionSome R := by
  rw [script_range]
  constructor
  · rintro ⟨F, fin, ne, cov, h⟩
    refine ⟨F, fin.to_subtype, ne.to_subtype, fun w d => w ∈ d.1, fun w => ?_, Set.ext fun c => ?_⟩
    · obtain ⟨d, hd, hw⟩ : w ∈ ⋃₀ F := cov ▸ Set.mem_univ w
      exact ⟨⟨d, hd⟩, hw⟩
    · rw [h]; exact ⟨fun ⟨d, hd, k⟩ => ⟨⟨d, hd⟩, k⟩, fun ⟨d, k⟩ => ⟨d.1, d.2, k⟩⟩
  · rintro ⟨A, _, ⟨a₀⟩, R, tot, rfl⟩
    refine ⟨Set.range fun a => {w | R w a}, Set.finite_range _, ⟨_, a₀, rfl⟩, ?_, fun c => ?_⟩
    · exact Set.eq_univ_of_forall fun w => let ⟨a, h⟩ := tot w; ⟨_, ⟨a, rfl⟩, h⟩
    · simp only [Set.exists_range_iff]; rfl

/-- "Which situation is it?" is an issue, hence Y0's act exists, but no script asks it when `W` is infinite. -/
theorem which_situation {W : Type} [Infinite W] :
    _root_.Inquiry.Resolution.IsIssue {c : Set W | c.Subsingleton} ∧
      ¬ ∃ f : Set W → Set W, Script f ∧ ∀ c, c ∈ {c : Set W | c.Subsingleton} ↔ Quiet f c := by
  refine ⟨⟨Set.subsingleton_empty, fun s t h hs => hs.anti h, fun w => Set.subsingleton_singleton⟩, ?_⟩
  rw [script_range]
  rintro ⟨F, fin, _, cov, h⟩
  have : (⋃₀ F).Finite := fin.sUnion fun d hd => ((h d).2 ⟨d, hd, subset_rfl⟩ : d.Subsingleton).finite
  rw [cov] at this
  exact Set.infinite_univ this

/-- The guard is a yes/no question already: with the stop deed, alone, it asks exactly "whether `p`". -/
theorem guard_is_polar {L : Type*} [HeytingAlgebra L] (p a c : L) :
    Quiet (whenA p (say a)) c ↔ c ≤ p ∨ c ⊓ p ≤ a := by
  have el : ∀ c, whenA p (say a) c ≤ c := N3.script_elim (.when p (.say a))
  rw [← not_iff_not, N3.not_quiet_iff el]
  simp only [N3.when_redirects_iff, not_or]
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    exact ⟨h1, fun h => h3 ((le_inf inf_le_left h2).trans h)⟩
  · rintro ⟨h1, h2⟩; exact ⟨p, h1, inf_le_right, h2⟩

/-! ## A3. N1: single occupancy -/
section Capacity
variable {X : Type*} [DecidableEq X]

/-- With room for `n` occupants, a place has rival fillings iff there is room left and more than `n` things to
place.  `n = 1` is N1's vacancy; with no bound there are never rivals. -/
theorem rivals_iff_bound (n : ℕ) (S : Finset X) (hS : S.card ≤ n) :
    (∃ A B : Finset X, S ⊆ A ∧ S ⊆ B ∧ A.card ≤ n ∧ B.card ≤ n ∧ ¬ ∃ C : Finset X, A ⊆ C ∧ B ⊆ C ∧ C.card ≤ n) ↔
      S.card < n ∧ ∃ U : Finset X, n < U.card := by
  constructor
  · rintro ⟨A, B, hA, hB, cA, cB, h⟩
    have big : n < (A ∪ B).card := by
      by_contra k; exact h ⟨A ∪ B, Finset.subset_union_left, Finset.subset_union_right, not_lt.1 k⟩
    refine ⟨lt_of_le_of_ne hS fun e => ?_, _, big⟩
    have a := Finset.eq_of_subset_of_card_le hA (by omega)
    have b := Finset.eq_of_subset_of_card_le hB (by omega)
    rw [← a, ← b, Finset.union_self] at big; omega
  · rintro ⟨hlt, U, hU⟩
    obtain ⟨V, hSV, -, hV⟩ := Finset.exists_subsuperset_card_eq (n := n + 1)
      (Finset.subset_union_left (s₁ := S) (s₂ := U)) (by omega)
      (by have := Finset.card_le_card (Finset.subset_union_right (s₁ := S) (s₂ := U)); omega)
    have : 1 < (V \ S).card := by rw [Finset.card_sdiff_of_subset hSV]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 this
    rw [Finset.mem_sdiff] at hx hy
    have sub : ∀ z, z ∉ S → S ⊆ V.erase z := fun z hz s hs =>
      Finset.mem_erase.2 ⟨fun e => hz (e ▸ hs), hSV hs⟩
    refine ⟨V.erase x, V.erase y, sub x hx.2, sub y hy.2, by rw [Finset.card_erase_of_mem hx.1]; omega,
      by rw [Finset.card_erase_of_mem hy.1]; omega, ?_⟩
    rintro ⟨C, h1, h2, hC⟩
    have : V ⊆ C := fun z hz => by
      by_cases e : z = x
      · exact h2 (Finset.mem_erase.2 ⟨e ▸ hxy, hz⟩)
      · exact h1 (Finset.mem_erase.2 ⟨e, hz⟩)
    have := Finset.card_le_card this; omega
end Capacity

/-- What settles "what stands at `p`?", `h w` being the single occupant in situation `w`. -/
def OneOccupant {W X : Type*} (h : W → X) : Set (Set W) := {c | ∀ v ∈ c, ∀ w ∈ c, h v = h w}

/-- Single occupancy is "exactly one full answer per situation": overlapping settling commitments merge.
A script can ask a question that does not have this property. -/
theorem one_answer : (∀ {W X : Type} (h : W → X) (c d : Set W), c ∈ OneOccupant h → d ∈ OneOccupant h →
      (c ∩ d).Nonempty → c ∪ d ∈ OneOccupant h) ∧
    ∃ f : Set (Fin 3) → Set (Fin 3), Script f ∧ ∀ (X : Type) (h : Fin 3 → X), ¬ ∀ c, c ∈ OneOccupant h ↔ Quiet f c := by
  have merge : ∀ {W X : Type} (h : W → X) (c d : Set W), c ∈ OneOccupant h → d ∈ OneOccupant h →
      (c ∩ d).Nonempty → c ∪ d ∈ OneOccupant h := by
    rintro W X h c d hc hd ⟨u, uc, ud⟩
    have : ∀ v ∈ c ∪ d, h v = h u := by
      rintro v (hv | hv)
      exacts [hc v hv u uc, hd v hv u ud]
    exact fun v hv w hw => (this v hv).trans (this w hw).symm
  refine ⟨merge, ?_⟩
  obtain ⟨f, hf, e⟩ := (script_range {c : Set (Fin 3) | ∃ d ∈ ({{0, 1}, {1, 2}} : Set (Set (Fin 3))), c ⊆ d}).2
    ⟨{{0, 1}, {1, 2}}, by simp, by simp, by ext x; fin_cases x <;> simp, fun c => Iff.rfl⟩
  refine ⟨f, hf, fun X h k => ?_⟩
  have m := merge h {0, 1} {1, 2} ((k _).2 ((e _).1 ⟨_, by simp, subset_rfl⟩))
    ((k _).2 ((e _).1 ⟨_, by simp, subset_rfl⟩)) ⟨1, by simp, by simp⟩
  obtain ⟨d, hd, hs⟩ := (e _).2 ((k _).1 m)
  rcases hd with rfl | rfl
  · have := hs (show (2 : Fin 3) ∈ _ by simp); simp at this
  · have := hs (show (0 : Fin 3) ∈ _ by simp); simp at this

/-! ## A4. N2: which determination, and which condition -/

/-- What is held never singles out an open determination: one that respects every renaming fixing what is held
is constant on it. -/
theorem no_canonical_concern {P Q R : Type*} (q : P → Q) (α : P → R) :
    (∀ σ : Equiv.Perm P, q ∘ σ = q → α ∘ σ = α) ↔ ∀ x y, q x = q y → α x = α y := by
  classical
  constructor
  · intro h x y e
    have := h (Equiv.swap x y) (funext fun z => by
      by_cases h1 : z = x
      · subst h1; simp [e]
      by_cases h2 : z = y
      · subst h2; simp [e]
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2])
    simpa using (congrFun this y)
  · intro h σ e; funext x; exact h _ _ (congrFun e x)

open N2 (Pivot Up Arr MinS)

section Turn
variable {I : Type*} [DecidableEq I]

/-- Upward closure is essential for one turning bearer: "an odd number" turns twice. -/
theorem odd_turns_twice : ∃ (F : Finset (Fin 3) → Prop), ¬ F ∅ ∧ Pivot F [0, 1, 2] 0 ∧ Pivot F [0, 1, 2] 2 :=
  ⟨fun B => B.card % 2 = 1, by simp, ⟨[], [1, 2], rfl, by simp, by simp⟩, ⟨[0, 1], [], rfl, by simp, by decide⟩⟩

/-- Weaker and enough: ask for the first turn.  No closure is needed for it to be unique. -/
def FirstTurn (F : Finset I → Prop) (l : List I) (i : I) : Prop :=
  ∃ p s, l = p ++ i :: s ∧ (∀ q, q <+: p → ¬ F q.toFinset) ∧ F (insert i p.toFinset)

theorem first_turn_unique {F : Finset I → Prop} {l : List I} {i j : I}
    (hi : FirstTurn F l i) (hj : FirstTurn F l j) : i = j := by
  obtain ⟨p, s, rfl, hp, hp'⟩ := hi
  obtain ⟨q, t, e, hq, hq'⟩ := hj
  have key : ∀ (p a : List I) (b : I), (p ++ [b]) <+: p ++ b :: a := fun p a b => ⟨a, by simp⟩
  have fin : ∀ (p : List I) (b : I), (p ++ [b]).toFinset = insert b p.toFinset := fun p b => by ext; simp
  rcases List.append_eq_append_iff.1 e with ⟨a, rfl, h⟩ | ⟨a, rfl, h⟩
  · cases a with
    | nil => simp at h; exact h.1
    | cons b a =>
      simp at h; obtain ⟨rfl, -⟩ := h
      exact absurd (by rwa [fin]) (hq _ (key p a i))
  · cases a with
    | nil => simp at h; exact h.1.symm
    | cons b a =>
      simp at h; obtain ⟨rfl, -⟩ := h
      exact absurd (by rwa [fin]) (hp _ (key q a j))

theorem firstTurn_iff_pivot {F : Finset I → Prop} (hF : Up F) (l : List I) (i : I) :
    FirstTurn F l i ↔ Pivot F l i := by
  constructor
  · rintro ⟨p, s, e, h, k⟩; exact ⟨p, s, e, h p (List.prefix_refl p), k⟩
  · rintro ⟨p, s, e, h, k⟩
    exact ⟨p, s, e, fun q hq hFq => h (hF (fun x hx => by simp at hx ⊢; exact hq.subset hx) hFq), k⟩

/-! ## B1. The turning bearer and the ground completed first -/

/-- The outcome holds once some ground has all its premises. -/
def Cond (𝒢 : Set (Finset I)) (B : Finset I) : Prop := ∃ G ∈ 𝒢, G ⊆ B
/-- `G` is a ground completed at the first moment at which any is. -/
def Comp (𝒢 : Set (Finset I)) (l : List I) (G : Finset I) : Prop :=
  G ∈ 𝒢 ∧ ∃ p i s, l = p ++ i :: s ∧ ¬ Cond 𝒢 p.toFinset ∧ G ⊆ insert i p.toFinset

theorem cond_up (𝒢 : Set (Finset I)) : Up (Cond 𝒢) := fun _ _ h ⟨G, hG, k⟩ => ⟨G, hG, k.trans h⟩

/-- The turning bearer is a premise of every ground credited with it. -/
theorem comp_mem {𝒢 : Set (Finset I)} {l : List I} {G : Finset I} {i : I} (h : Comp 𝒢 l G) (hi : Pivot (Cond 𝒢) l i) :
    i ∈ G := by
  obtain ⟨hG, p, j, s, e, h1, h2⟩ := h
  obtain rfl := N2.pivot_unique (cond_up 𝒢) hi ⟨p, s, e, h1, G, hG, h2⟩
  by_contra k; exact h1 ⟨G, hG, (Finset.subset_insert_iff_of_notMem k).1 h2⟩

theorem pivot_comp {𝒢 : Set (Finset I)} {l : List I} {i : I} (hi : Pivot (Cond 𝒢) l i) : ∃ G, Comp 𝒢 l G := by
  obtain ⟨p, s, e, h1, G, hG, h2⟩ := hi; exact ⟨G, hG, p, i, s, e, h1, h2⟩

/-- Every member of a ground can be the last of it to come, with nothing else complete. -/
theorem arrange {𝒢 : Set (Finset I)} (anti : IsAntichain (· ⊆ ·) 𝒢) {A G : Finset I} (hG : G ∈ 𝒢) (hA : G ⊆ A)
    {a : I} (ha : a ∈ G) : ∃ l, Arr A l ∧ Pivot (Cond 𝒢) l a ∧ ∀ H, Comp 𝒢 l H ↔ H = G := by
  have np : ¬ Cond 𝒢 (G.erase a).toList.toFinset := by
    rintro ⟨H, hH, k⟩
    rw [Finset.toList_toFinset] at k
    have := anti.eq hH hG (k.trans (Finset.erase_subset _ _))
    subst this; exact Finset.notMem_erase a H (k ha)
  have pv : Pivot (Cond 𝒢) ((G.erase a).toList ++ a :: (A \ G).toList) a :=
    ⟨_, _, rfl, np, G, hG, by simp [Finset.insert_erase ha]⟩
  refine ⟨_, ⟨?_, ?_⟩, pv, fun H => ⟨?_, ?_⟩⟩
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, by simp [Finset.nodup_toList, ha], ?_⟩
    intro x hx y hy e
    subst e
    simp at hx hy
    rcases hy with h | h
    exacts [hx.1 h, h.2 hx.2]
  · ext x
    simp only [List.toFinset_append, List.toFinset_cons, Finset.toList_toFinset, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro (h | rfl | h)
      exacts [hA h.2, hA ha, h.1]
    · intro h; by_cases x = a <;> by_cases x ∈ G <;> tauto
  · rintro ⟨hH, p, i, s, e, h1, h2⟩
    obtain rfl := N2.pivot_unique (cond_up 𝒢) pv ⟨p, s, e, h1, H, hH, h2⟩
    obtain ⟨p', s', e', h1', G', hG', h2'⟩ := pv
    refine anti.eq hH hG fun x hx => ?_
    have : p.length = (G.erase a).toList.length := by
      rcases List.append_eq_append_iff.1 e with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
      · cases u with
        | nil => simp [hu]
        | cons b u =>
          simp at h
          exfalso; refine h1 ⟨G, hG, ?_⟩
          rw [hu, ← h.1]; intro y hy; simp; tauto
      · cases u with
        | nil => simp [hu]
        | cons b u =>
          simp at h
          exfalso; refine np ⟨H, hH, h2.trans ?_⟩
          rw [hu, ← h.1]; intro y hy; simp at hy ⊢; tauto
    have pe := (List.append_inj e this.symm).1
    have := h2 hx
    rw [← pe, Finset.toList_toFinset, Finset.insert_erase ha] at this; exact this
  · rintro rfl; exact ⟨hG, _, _, _, rfl, np, by simp [Finset.insert_erase ha]⟩

/-- The credited ground fixes the turning bearer iff it is a single premise. -/
theorem ground_fixes_bearer_iff {𝒢 : Set (Finset I)} (anti : IsAntichain (· ⊆ ·) 𝒢) {A G : Finset I} (hG : G ∈ 𝒢)
    (hA : G ⊆ A) (ne : G.Nonempty) :
    (∀ l l' i j, Arr A l → Arr A l' → Comp 𝒢 l G → Comp 𝒢 l' G → Pivot (Cond 𝒢) l i → Pivot (Cond 𝒢) l' j → i = j) ↔
      G.card = 1 := by
  constructor
  · intro h
    refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_) ne.card_pos
    obtain ⟨l, hl, p, c⟩ := arrange anti hG hA ha
    obtain ⟨l', hl', p', c'⟩ := arrange anti hG hA hb
    exact h l l' a b hl hl' ((c G).2 rfl) ((c' G).2 rfl) p p'
  · intro h l l' i j _ _ c c' p p'
    exact Finset.card_le_one.1 h.le i (comp_mem c p) j (comp_mem c' p')

/-- The turning bearer fixes the credited grounds iff it belongs to one ground only. -/
theorem bearer_fixes_ground_iff {𝒢 : Set (Finset I)} (anti : IsAntichain (· ⊆ ·) 𝒢) {A : Finset I}
    (hA : ∀ G ∈ 𝒢, G ⊆ A) (i : I) :
    (∀ l l', Arr A l → Arr A l' → Pivot (Cond 𝒢) l i → Pivot (Cond 𝒢) l' i → ∀ G, Comp 𝒢 l G ↔ Comp 𝒢 l' G) ↔
      ∀ G ∈ 𝒢, ∀ H ∈ 𝒢, i ∈ G → i ∈ H → G = H := by
  constructor
  · intro h G hG H hH iG iH
    obtain ⟨l, hl, p, c⟩ := arrange anti hG (hA G hG) iG
    obtain ⟨l', hl', p', c'⟩ := arrange anti hH (hA H hH) iH
    exact (c' G).1 ((h l l' hl hl' p p' G).1 ((c G).2 rfl))
  · intro h
    have one : ∀ l l', Pivot (Cond 𝒢) l i → Pivot (Cond 𝒢) l' i → ∀ G, Comp 𝒢 l G → Comp 𝒢 l' G := by
      intro l l' p p' G c
      obtain ⟨H, c'⟩ := pivot_comp p'
      rwa [h G c.1 H c'.1 (comp_mem c p) (comp_mem c' p')]
    exact fun l l' _ _ p p' G => ⟨one l l' p p' G, one l' l p' p G⟩
end Turn

/-! ## B2. The record that answers withdrawals and credit -/
section Record
variable {S : Type*} [DecidableEq S]

/-- Grounds in order of completion; the credited one after withdrawing `T` is the first untouched by `T`. -/
def credit (Γ : List (Finset S)) (T : Finset S) : Option (Finset S) := Γ.find? fun G => Disjoint G T
/-- `T` spoils every ground. -/
def Removes (𝒢 : Set (Finset S)) (T : Finset S) : Prop := ∀ G ∈ 𝒢, ¬ Disjoint G T

theorem credit_none (Γ : List (Finset S)) (T : Finset S) : credit Γ T = none ↔ Removes {G | G ∈ Γ} T := by
  simp [credit, Removes]

/-- `credit` is B1's notion: if `Γ` lists the grounds in the order in which `l` completes them (ties anyhow), the
ground credited after withdrawing `T` is one completed first among those `T` leaves whole. -/
theorem credit_comp {Γ : List (Finset S)} {l : List S} (h0 : ∅ ∉ Γ)
    (sorted : Γ.Pairwise fun G H => ∀ n, H ⊆ (l.take n).toFinset → G ⊆ (l.take n).toFinset)
    {T G : Finset S} (hG : credit Γ T = some G) (hl : G ⊆ l.toFinset) : Comp {H | H ∈ Γ ∧ Disjoint H T} l G := by
  obtain ⟨d, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.1 hG
  have mem : G ∈ {H | H ∈ as ++ G :: bs ∧ Disjoint H T} := ⟨by simp, by simpa using d⟩
  obtain ⟨i, p, s, e, h1, H, ⟨hH, dH⟩, h2⟩ := N2.pivot_exists (F := Cond {H | H ∈ as ++ G :: bs ∧ Disjoint H T})
    (by rintro ⟨H, ⟨hH, -⟩, k⟩; exact h0 (Finset.subset_empty.1 k ▸ hH)) (l := l) ⟨G, mem, hl⟩
  refine ⟨mem, p, i, s, e, h1, ?_⟩
  rcases List.mem_append.1 hH with h | h
  · have := has H h; simp [dH] at this
  rcases List.mem_cons.1 h with rfl | h
  · exact h2
  have t : (l.take (p.length + 1)).toFinset = insert i p.toFinset := by
    rw [e, List.take_append, List.take_of_length_le (by omega)]; ext; simp
  rw [← t] at h2 ⊢
  exact (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1 H h _ h2

/-- Withdrawal alone: joint grounds are told apart by their minimal spoiling sets of at most `k` premises. -/
theorem verdict_law (𝒢 ℋ : Set (Finset S)) (k : ℕ) :
    (∀ T : Finset S, T.card ≤ k → (Removes 𝒢 T ↔ Removes ℋ T)) ↔
      ∀ T : Finset S, T.card ≤ k → (Minimal (Removes 𝒢) T ↔ Minimal (Removes ℋ) T) := by
  have up : ∀ (𝒢 : Set (Finset S)) {T U : Finset S}, T ⊆ U → Removes 𝒢 T → Removes 𝒢 U :=
    fun 𝒢 T U h r G hG d => r G hG (d.mono_right h)
  constructor
  · intro h T hT
    refine and_congr (h T hT) (forall_congr' fun U => ?_)
    refine ⟨fun hm hU le => hm ?_ le, fun hm hU le => hm ?_ le⟩
    exacts [(h U ((Finset.card_le_card le).trans hT)).2 hU, (h U ((Finset.card_le_card le).trans hT)).1 hU]
  · intro h T hT
    have key : ∀ {𝒢 ℋ : Set (Finset S)}, (∀ T : Finset S, T.card ≤ k → (Minimal (Removes 𝒢) T → Minimal (Removes ℋ) T)) →
        Removes 𝒢 T → Removes ℋ T := by
      intro 𝒢 ℋ h r
      obtain ⟨M, hM, m⟩ := exists_minimal_le_of_wellFoundedLT (Removes 𝒢) T r
      exact up ℋ hM (h M ((Finset.card_le_card hM).trans hT) m).prop
    exact ⟨key fun T hT => (h T hT).1, key fun T hT => (h T hT).2⟩

/-- Grounds that are credited after some withdrawal of at most `k` premises. -/
def Needed (k : ℕ) (Γ : List (Finset S)) (G : Finset S) : Prop := ∃ T : Finset S, T.card ≤ k ∧ credit Γ T = some G
open Classical in
noncomputable def keep (k : ℕ) (Γ : List (Finset S)) : List (Finset S) := Γ.filter fun G => decide (Needed k Γ G)

theorem find_filter {α : Type*} (p q : α → Bool) (l : List α) (h : ∀ a, l.find? p = some a → q a = true) :
    (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hp : p a = true
    · have := h a (by simp [hp]); simp [this, hp]
    · have hp' : p a = false := by simpa using hp
      have := ih fun b hb => h b (by simpa [List.find?_cons, hp'] using hb)
      by_cases hq : q a = true <;> simp [hq, hp', this]

/-- The needed grounds, in order, answer every credit and every verdict up to depth `k`. -/
theorem keep_answers (k : ℕ) (Γ : List (Finset S)) {T : Finset S} (hT : T.card ≤ k) :
    credit (keep k Γ) T = credit Γ T :=
  find_filter _ _ _ fun G hG => by simpa using ⟨T, hT, hG⟩

/-- None can be left out: any list that answers the same credits contains them. -/
theorem keep_least {k : ℕ} {Γ Δ : List (Finset S)} (h : ∀ T : Finset S, T.card ≤ k → credit Δ T = credit Γ T)
    {G : Finset S} (hG : G ∈ keep k Γ) : G ∈ Δ := by
  obtain ⟨T, hT, e⟩ : Needed k Γ G := by simpa [keep] using (List.mem_filter.1 hG).2
  exact List.mem_of_find?_eq_some ((h T hT).trans e)

theorem pairs_bound (r : ℕ) : ∀ (k : ℕ) (L : List (Finset S × Finset S)),
    L.Pairwise (fun e e' => ¬ Disjoint e.1 e'.2) → (∀ e ∈ L, Disjoint e.1 e.2 ∧ e.1.card ≤ r ∧ e.2.card ≤ k) →
      L.length ≤ ∑ j ∈ Finset.range (k+1), r ^ j := by
  have count : ∀ (G : Finset S) (L : List (Finset S × Finset S)), (∀ e ∈ L, ¬ Disjoint G e.2) →
      L.length ≤ ∑ x ∈ G, (L.filter fun e => x ∈ e.2).length := by
    intro G L h
    induction L with
    | nil => simp
    | cons e L ih =>
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (h e (by simp))
      have := ih fun e' he' => h e' (by simp [he'])
      have s : ∑ y ∈ G, ((e :: L).filter fun e => y ∈ e.2).length =
          ∑ y ∈ G, ((L.filter fun e => y ∈ e.2).length + if y ∈ e.2 then 1 else 0) :=
        Finset.sum_congr rfl fun y _ => by by_cases k : y ∈ e.2 <;> simp [k]
      rw [s, Finset.sum_add_distrib]
      have : 1 ≤ ∑ y ∈ G, if y ∈ e.2 then 1 else 0 :=
        le_trans (by simp [hx']) (Finset.single_le_sum (f := fun y => if y ∈ e.2 then 1 else 0) (by simp) hx)
      simp only [List.length_cons]; omega
  intro k
  induction k with
  | zero =>
    intro L hp h
    match L with
    | [] => simp
    | [_] => simp
    | e :: e' :: L =>
      have h1 := (List.pairwise_cons.1 hp).1 e' (by simp)
      have h2 : e'.2 = ∅ := by simpa using (h e' (by simp)).2.2
      simp [h2] at h1
  | succ k ih =>
    intro L hp h
    match L with
    | [] => simp
    | e :: L =>
      rw [List.pairwise_cons] at hp
      have each : ∀ x ∈ e.1, (L.filter fun e => x ∈ e.2).length ≤ ∑ j ∈ Finset.range (k+1), r ^ j := by
        intro x _
        have := ih ((L.filter fun e => x ∈ e.2).map fun e => (e.1, e.2.erase x)) ?_ ?_
        · simpa using this
        · rw [List.pairwise_map, List.pairwise_filter]
          refine hp.2.imp_of_mem ?_
          intro a b ha hb hab xa _
          obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.1 hab
          refine Finset.not_disjoint_iff.2 ⟨y, hy, Finset.mem_erase.2 ⟨?_, hy'⟩⟩
          rintro rfl
          exact Finset.disjoint_left.1 (h a (by simp [ha])).1 hy (by simpa using xa)
        · intro e' he'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he'
          rw [List.mem_filter] at ha
          have hx : x ∈ a.2 := by simpa using ha.2
          obtain ⟨h1, h2, h3⟩ := h a (by simp [ha.1])
          exact ⟨h1.mono_right (Finset.erase_subset _ _), h2, by simp only [Finset.card_erase_of_mem hx]; omega⟩
      have := (count e.1 L hp.1).trans (Finset.sum_le_sum each)
      rw [Finset.sum_const, smul_eq_mul] at this
      have := this.trans (Nat.mul_le_mul_right _ (h e (by simp)).2.1)
      rw [Finset.mul_sum] at this
      rw [Finset.sum_range_succ', List.length_cons, pow_zero]
      have : ∑ j ∈ Finset.range (k+1), r ^ (j+1) = ∑ i ∈ Finset.range (k+1), r * r ^ i :=
        Finset.sum_congr rfl fun j _ => pow_succ' r j
      omega

/-- Size of the least record: for grounds of at most `r` premises at most `1 + r + ⋯ + r ^ k`, however many
grounds there are. -/
theorem keep_length (k r : ℕ) (Γ : List (Finset S)) (nd : Γ.Nodup) (hr : ∀ G ∈ Γ, G.card ≤ r) :
    (keep k Γ).length ≤ ∑ j ∈ Finset.range (k+1), r ^ j := by
  classical
  have ex : ∀ G, ∃ T : Finset S, G ∈ keep k Γ → T.card ≤ k ∧ credit (keep k Γ) T = some G := fun G => by
    by_cases h : G ∈ keep k Γ
    · obtain ⟨T, hT, e⟩ : Needed k Γ G := by simpa [keep] using (List.mem_filter.1 h).2
      exact ⟨T, fun _ => ⟨hT, (keep_answers k Γ hT).trans e⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose t ht using ex
  have pw : ∀ Δ : List (Finset S), Δ.Nodup → (∀ G ∈ Δ, credit Δ (t G) = some G) →
      Δ.Pairwise fun G G' => ¬ Disjoint G (t G') := by
    intro Δ
    induction Δ with
    | nil => intros; exact .nil
    | cons H Δ ih =>
      intro nd h
      rw [List.nodup_cons] at nd
      have sep : ∀ G ∈ Δ, ¬ Disjoint H (t G) := fun G hG d => by
        have := h G (by simp [hG])
        simp only [credit, List.find?_cons, d, decide_true, Option.some.injEq] at this
        exact nd.1 (this ▸ hG)
      refine .cons sep (ih nd.2 fun G hG => ?_)
      have := h G (by simp [hG])
      simpa [credit, List.find?_cons, sep G hG] using this
  have := pairs_bound r k ((keep k Γ).map fun G => (G, t G))
    (List.pairwise_map.2 (pw _ (nd.filter _) fun G hG => (ht G hG).2)) ?_
  · simpa using this
  · intro e he
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 he
    have := List.find?_some (ht G hG).2
    exact ⟨by simpa using this, hr G (List.mem_of_mem_filter hG), (ht G hG).1⟩

/-- Obstruction for joint grounds: not even the order of the needed grounds is needed. -/
theorem order_partly_idle : ∃ Γ Δ : List (Finset (Fin 4)), Γ ≠ Δ ∧ Γ.Perm Δ ∧ (∀ G ∈ Γ, Needed 1 Γ G) ∧
    ∀ T : Finset (Fin 4), T.card ≤ 1 → credit Γ T = credit Δ T := by
  refine ⟨[{0, 1}, {0, 2}, {1, 3}], [{0, 1}, {1, 3}, {0, 2}], by decide, by decide, ?_, by decide⟩
  intro G hG
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl
  exacts [⟨∅, by decide, by decide⟩, ⟨{1}, by decide, by decide⟩, ⟨{0}, by decide, by decide⟩]

theorem find_take : ∀ (a : List S), a.Nodup → ∀ (k : ℕ) (T : Finset S), T.card ≤ k →
    (a.take (k+1)).find? (fun s => s ∉ T) = a.find? fun s => s ∉ T
  | [], _, _, _, _ => by simp
  | x :: a, nd, k, T, hT => by
    rw [List.nodup_cons] at nd
    by_cases hx : x ∈ T
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := Finset.card_pos.2 ⟨x, hx⟩; omega⟩
      have ih := find_take a nd.2 k (T.erase x) (by rw [Finset.card_erase_of_mem hx]; omega)
      have c : ∀ m : List S, x ∉ m → (m.find? fun s => s ∉ T.erase x) = m.find? fun s => s ∉ T := fun m hm =>
        List.find?_congr fun s hs => by
          have : s ≠ x := fun e => hm (e ▸ hs)
          simp [this]
      rw [c a nd.1, c _ fun h => nd.1 (List.mem_of_mem_take h)] at ih
      simpa [List.find?_cons, hx] using ih
    · simp [hx]

/-- Grounds of one premise: the least record for credit after every withdrawal of at most `k` is exactly the
first `k + 1` in order. -/
theorem first_law : ∀ (k : ℕ) {a b : List S}, a.Nodup → b.Nodup →
    ((∀ T : Finset S, T.card ≤ k → (a.find? fun s => s ∉ T) = b.find? fun s => s ∉ T) ↔ a.take (k+1) = b.take (k+1)) := by
  intro k a b na nb
  refine ⟨?_, fun h T hT => by rw [← find_take a na k T hT, h, find_take b nb k T hT]⟩
  induction k generalizing a b with
  | zero =>
    intro h
    have := h ∅ (by simp)
    cases a <;> cases b <;> simp_all
  | succ k ih =>
    intro h
    have h0 := h ∅ (by simp)
    match a, b with
    | [], [] => rfl
    | [], _ :: _ => simp at h0
    | _ :: _, [] => simp at h0
    | x :: a, y :: b =>
      obtain rfl : x = y := by simpa using h0
      rw [List.nodup_cons] at na nb
      rw [List.take_succ_cons, List.take_succ_cons, ih na.2 nb.2 fun T hT => ?_]
      have := h (insert x T) ((Finset.card_insert_le _ _).trans (by omega))
      have c : ∀ m : List S, x ∉ m → (m.find? fun s => s ∉ insert x T) = m.find? fun s => s ∉ T := fun m hm =>
        List.find?_congr fun s hs => by
          have : s ≠ x := fun e => hm (e ▸ hs)
          simp [this]
      rwa [List.find?_cons, List.find?_cons, show (decide (x ∉ insert x T)) = false by simp, c a na.1, c b nb.1] at this

/-- `credit` on one-premise grounds is the case above. -/
theorem credit_singles (a : List S) (T : Finset S) :
    credit (a.map fun s => {s}) T = (a.find? fun s => s ∉ T).map fun s => {s} := by
  induction a with
  | nil => rfl
  | cons x a ih => by_cases h : x ∈ T <;> simp_all [credit, List.find?_cons]
end Record

/-! ## B3. The corpus from the law -/
section Corpus
open Cascade.Withdrawal.SurvivalDepth (SameAtDepth)
open Cascade.Inquiry.Attribution.InterventionEquivalence

/-- `SurvivalDepth.sameAtDepth_iff`: one-premise grounds, whose only minimal spoiling set is the whole support. -/
theorem sameAtDepth {α : Type*} (h : ℕ) (A B : Finset α) : SameAtDepth h A B ↔ A = B ∨ (h < A.card ∧ h < B.card) := by
  classical
  have rem : ∀ (A T : Finset α), Removes {G | ∃ s ∈ A, G = {s}} T ↔ A ⊆ T := fun A T => by
    simp only [Removes, Set.mem_ofPred_eq, Finset.subset_iff]
    exact ⟨fun h s hs => by simpa using h {s} ⟨s, hs, rfl⟩, by rintro h _ ⟨s, hs, rfl⟩; simpa using h hs⟩
  have min : ∀ (A T : Finset α), Minimal (Removes {G | ∃ s ∈ A, G = {s}}) T ↔ T = A := fun A T => by
    simp only [Minimal, rem]
    exact ⟨fun k => (k.2 subset_rfl k.1).antisymm k.1, by rintro rfl; exact ⟨subset_rfl, fun _ h _ => h⟩⟩
  have := verdict_law {G | ∃ s ∈ A, G = {s}} {G | ∃ s ∈ B, G = {s}} h
  simp only [rem, min] at this
  rw [SameAtDepth, this]
  constructor
  · intro k
    by_cases hA : A.card ≤ h
    · exact .inl ((k A hA).1 rfl)
    by_cases hB : B.card ≤ h
    · exact .inl ((k B hB).2 rfl).symm
    exact .inr ⟨by omega, by omega⟩
  · rintro (rfl | ⟨h1, h2⟩) T hT
    · rfl
    · exact iff_of_false (by rintro rfl; omega) (by rintro rfl; omega)

open Classical Cascade.Histories.Records in
/-- `WithdrawnGrounds.surv_sdiff_congr_iff`: the exclusion of a reading has joint grounds, the sets of admitted
grounds that rule out every history with that reading. -/
theorem surv_congr {Hist Y : Type*} {v : Hist → Y} {H H' : Set Hist} {A : Finset (Set Hist)} {n : ℕ} :
    (∀ T : Finset (Set Hist), T.card ≤ n → surv v H (A \ T) = surv v H' (A \ T)) ↔
      ∀ y, ∀ T : Finset (Set Hist), T.card ≤ n →
        (Minimal (fun T => y ∈ surv v H (A \ T)) T ↔ Minimal (fun T => y ∈ surv v H' (A \ T)) T) := by
  have rem : ∀ (H : Set Hist) (y : Y) (T : Finset (Set Hist)),
      Removes {G | G ⊆ A ∧ ∀ h ∈ H, v h = y → ∃ ψ ∈ G, h ∉ ψ} T ↔ y ∈ surv v H (A \ T) := by
    intro H y T
    rw [mem_surv_sdiff_iff]
    constructor
    · intro r
      by_contra k; push Not at k
      refine r (A \ T) ⟨Finset.sdiff_subset, fun h hh e => ?_⟩ Finset.sdiff_disjoint
      obtain ⟨ψ, h1, h2⟩ := Finset.not_subset.1 (k h hh e)
      rw [Finset.mem_filter] at h1
      exact ⟨ψ, Finset.mem_sdiff.2 ⟨h1.1, h2⟩, h1.2⟩
    · rintro ⟨h, hh, e, sub⟩ G ⟨hG, k⟩ d
      obtain ⟨ψ, h1, h2⟩ := k h hh e
      exact Finset.disjoint_left.1 d h1 (sub (Finset.mem_filter.2 ⟨hG h1, h2⟩))
  have law := fun y => verdict_law {G | G ⊆ A ∧ ∀ h ∈ H, v h = y → ∃ ψ ∈ G, h ∉ ψ}
    {G | G ⊆ A ∧ ∀ h ∈ H', v h = y → ∃ ψ ∈ G, h ∉ ψ} n
  have ext : ∀ (H : Set Hist) (y : Y), Removes {G | G ⊆ A ∧ ∀ h ∈ H, v h = y → ∃ ψ ∈ G, h ∉ ψ} =
      fun T => y ∈ surv v H (A \ T) := fun H y => funext fun T => propext (rem H y T)
  simp only [ext] at law
  rw [← forall_congr' law]
  simp only [Set.ext_iff]
  exact ⟨fun h y T hT => h T hT y, fun h T hT y => h y T hT⟩

/-- Closed barriers in the order the cart meets them. -/
def met (o : Order) (s : Settings) : List (Fin 2) :=
  List.filter s (match o with | .firstThenSecond => ([0, 1] : List (Fin 2)) | .secondThenFirst => [1, 0])

theorem arrester_eq (o : Order) (s : Settings) : arrester o s = (met o s).find? fun i => i ∉ (∅ : Finset (Fin 2)) := by
  cases o <;> revert s <;> decide

/-- The two barriers: after every release the stop verdicts agree, and the first-in-order record differs already
at depth `0`; so no function of the stop profile names the arrester. -/
theorem barriers (crit : (Settings → Bool) → Settings → Option (Fin 2)) :
    (∀ T, credit ((met .firstThenSecond bothClosed).map fun s => {s}) T = none ↔
      credit ((met .secondThenFirst bothClosed).map fun s => {s}) T = none) ∧
    ¬ ∀ o s, crit (stops o) s = arrester o s := by
  refine ⟨by decide, fun h => ?_⟩
  have e : arrester .firstThenSecond bothClosed = arrester .secondThenFirst bothClosed := by
    rw [← h, ← h, stops_eq]
  rw [arrester_eq, arrester_eq] at e
  have := (first_law 0 (by decide : (met .firstThenSecond bothClosed).Nodup)
    (by decide : (met .secondThenFirst bothClosed).Nodup)).1 fun T hT => by
      obtain rfl : T = ∅ := by simpa using hT
      exact e
  revert this; decide
end Corpus

/-! ## B4. One form of openness? -/
section Form
variable {L I : Type*} [SemilatticeInf L]

/-- Learn the contents in the order given, performing `f` after each. -/
def run (f : L → L) (x : I → L) (c : L) (l : List I) : L := l.foldl (fun s i => f (s ⊓ x i)) c

theorem run_append (f : L → L) (x : I → L) (c : L) (l : List I) (i : I) :
    run f x c (l ++ [i]) = f (run f x c l ⊓ x i) := by simp [run]

/-- Where an act is settled, performing it after each step is performing it once at the end. -/
theorem run_quiet {f : L → L} {c : L} (q : Quiet f c) (x : I → L) (l : List I) (hl : l ≠ []) :
    run f x c l = f (l.foldl (fun s i => s ⊓ x i) c) := by
  have le : ∀ l : List I, l.foldl (fun s i => s ⊓ x i) c ≤ c := fun l => by
    induction l using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton l i ih => simpa using inf_le_left.trans ih
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l i ih =>
    rw [run_append]
    by_cases h : l = []
    · subst h; simp [run]
    · rw [ih h]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set m := l.foldl (fun s i => s ⊓ x i) c with hm
      have hmc : m ≤ c := le l
      have e1 : f m ⊓ x i ≤ c := by rw [q m hmc]; exact inf_le_left.trans (inf_le_right.trans hmc)
      rw [q _ e1, q (m ⊓ x i) (inf_le_left.trans hmc), q m hmc]
      simp only [← inf_assoc, inf_idem]

theorem learnt_perm (x : I → L) (c : L) {l l' : List I} (h : l.Perm l') :
    l.foldl (fun s i => s ⊓ x i) c = l'.foldl (fun s i => s ⊓ x i) c :=
  h.foldl_eq' (fun a _ b _ s => inf_right_comm s (x a) (x b)) c

/-- If the order of learning makes a difference to an act, the act is open where one began. -/
theorem order_needs_open {f : L → L} {c : L} (x : I → L) {l l' : List I} (h : l.Perm l')
    (hne : run f x c l ≠ run f x c l') : ¬ Quiet f c := fun q => hne <| by
  by_cases e : l = []
  · subst e; rw [h.nil_eq]
  · have e' : l' ≠ [] := fun k => e (by subst k; exact h.eq_nil)
    rw [run_quiet q x l e, run_quiet q x l' e', learnt_perm x c h]
end Form

section Bridge
variable {I : Type*} [DecidableEq I]

/-- A commitment: which bearers have been taken, and which may have turned. -/
abbrev Com (I : Type*) := (Finset I)ᵒᵈ × Set I
def tk (i : I) : Com I := (OrderDual.toDual {i}, Set.univ)
def start : Com I := (OrderDual.toDual ∅, Set.univ)
open Classical in
/-- "It has turned by now", or "it has not turned yet". -/
noncomputable def bear (F : Finset I → Prop) : Com I → Com I :=
  fun c => (c.1, c.2 ∩ if F (OrderDual.ofDual c.1) then ↑(OrderDual.ofDual c.1) else (↑(OrderDual.ofDual c.1))ᶜ)

theorem bear_elim (F : Finset I → Prop) (c : Com I) : bear F c ≤ c := ⟨le_rfl, Set.inter_subset_left⟩

/-- One act of N3's kind, which mentions no bearer, produces N2's turning bearer. -/
theorem bear_run {F : Finset I → Prop} (hF : Up F) (h0 : ¬ F ∅) (l : List I) :
    OrderDual.ofDual (run (bear F) tk start l).1 = l.toFinset ∧
      (¬ F l.toFinset → (run (bear F) tk start l).2 = (↑l.toFinset : Set I)ᶜ) ∧
      ∀ i, Pivot F l i → (run (bear F) tk start l).2 = {i} := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun _ => by simp [run, start], ?_⟩
    rintro i ⟨p, s, e, -⟩; simp at e
  | append_singleton l a ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have fin : (l ++ [a]).toFinset = insert a l.toFinset := by ext; simp
    set s := run (bear F) tk start l with hs
    have g1 : OrderDual.ofDual (s ⊓ tk a).1 = insert a l.toFinset := by
      change OrderDual.ofDual s.1 ∪ {a} = _
      rw [h1]; ext; simp
    have g2 : (s ⊓ tk a).2 = s.2 := Set.inter_univ _
    rw [run_append, fin, ← hs]
    refine ⟨g1, fun hn => ?_, fun i hi => ?_⟩
    · have hl : ¬ F l.toFinset := fun h => hn (hF (Finset.subset_insert _ _) h)
      simp only [bear, g1, g2, hn, ite_false, h2 hl]
      ext x; simp
    · have hA : F (insert a l.toFinset) := by
        obtain ⟨p, t, e, -, k⟩ := hi
        rw [← fin, e]; exact hF (by intro x; simp; tauto) k
      simp only [bear, g1, g2, hA, ite_true]
      by_cases hl : F l.toFinset
      · obtain ⟨j, hj⟩ := N2.pivot_exists h0 hl
        have hj' : Pivot F (l ++ [a]) j := by
          obtain ⟨p, t, e, k⟩ := hj; exact ⟨p, t ++ [a], by simp [e], k⟩
        obtain rfl := N2.pivot_unique hF hi hj'
        have : i ∈ l := by obtain ⟨p, t, e, -⟩ := hj; simp [e]
        rw [h3 i hj]; ext x; simp; rintro rfl; exact .inr this
      · have hal : a ∉ l.toFinset := fun h => hl (by rwa [Finset.insert_eq_of_mem h] at hA)
        obtain rfl := N2.pivot_unique hF hi ⟨l, [], rfl, hl, hA⟩
        rw [h2 hl]; ext x; simp at hal ⊢
        constructor
        · rintro ⟨h, k⟩; tauto
        · rintro rfl; tauto

theorem arr_perm {A : Finset I} {l l' : List I} (h : Arr A l) (h' : Arr A l') : l.Perm l' :=
  (List.perm_ext_iff_of_nodup h.1 h'.1).2 fun a => by rw [← List.mem_toFinset, ← List.mem_toFinset, h.2, h'.2]

/-- One direction holds for the act itself: where N2 is open, so is `bear F` at the start. -/
theorem turn_open_act_open {F : Finset I → Prop} (hF : Up F) (h0 : ¬ F ∅) {A : Finset I} {l l' : List I} {i j : I}
    (hl : Arr A l) (hl' : Arr A l') (hi : Pivot F l i) (hj : Pivot F l' j) (ne : i ≠ j) :
    ¬ Quiet (bear F) (start : Com I) :=
  order_needs_open tk (arr_perm hl hl') fun e => ne <| by
    have := congrArg Prod.snd e
    rw [(bear_run hF h0 l).2.2 i hi, (bear_run hF h0 l').2.2 j hj] at this
    exact Set.singleton_injective this

/-- The converse fails: when only bearer `0` counts no order matters to who turned, and the act is open. -/
theorem act_open_turn_settled : ∃ F : Finset (Fin 2) → Prop, Up F ∧ ¬ F ∅ ∧
    (∃ i, ∀ l, Arr Finset.univ l → Pivot F l i) ∧ ¬ Quiet (bear F) (start : Com (Fin 2)) := by
  have up : Up fun B : Finset (Fin 2) => (0 : Fin 2) ∈ B := fun _ _ h k => h k
  refine ⟨fun B => (0 : Fin 2) ∈ B, up, by simp, ?_, fun q => ?_⟩
  · exact (N2.order_free_iff up (by simp) (by simp)).2 ⟨0, by simp, fun B _ => Iff.rfl⟩
  · have := Set.ext_iff.1 (congrArg Prod.snd (q (OrderDual.toDual {0}, Set.univ)
      ⟨Finset.empty_subset _, le_rfl⟩)) 1
    change (1 : Fin 2) ∈ (Set.univ ∩ _ : Set (Fin 2)) ↔ (1 : Fin 2) ∈ (Set.univ ∩ _ : Set (Fin 2)) ∩ Set.univ at this
    simp [start] at this

/-- The common form.  The turning bearer is independent of order iff some act settled at the start produces it.
So N2's openness is: no settled act of N3's yields the credit. -/
theorem settled_iff_quiet_act {F : Finset I → Prop} (hF : Up F) (h0 : ¬ F ∅) {A : Finset I} (hA : F A) :
    (∃ i, ∀ l, Arr A l → Pivot F l i) ↔
      ∃ g : Com I → Com I, (∀ c, g c ≤ c) ∧ Quiet g start ∧
        ∀ l, Arr A l → ∀ i, Pivot F l i → (run g tk start l).2 = {i} := by
  have ne : ∀ l, Arr A l → l ≠ [] := by rintro _ ⟨-, h⟩ rfl; exact h0 (by simpa [← h] using hA)
  constructor
  · rintro ⟨i, h⟩
    let a : Com I := (OrderDual.toDual ∅, {i})
    have q : Quiet (fun c : Com I => c ⊓ a) start := fun y _ => by
      dsimp only; rw [inf_right_comm, inf_eq_right.2 (show y ≤ start from ⟨Finset.empty_subset _, Set.subset_univ _⟩)]
    refine ⟨fun c => c ⊓ a, fun c => inf_le_left, q, fun l hl j hj => ?_⟩
    obtain rfl := N2.pivot_unique hF hj (h l hl)
    rw [run_quiet q tk l (ne l hl)]
    have : ∀ l : List I, (l.foldl (fun s i => s ⊓ tk i) (start : Com I)).2 = Set.univ := fun l => by
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l i ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (List.foldl (fun s i => s ⊓ tk i) (start : Com I) l).2 ∩ Set.univ = _; rw [ih]; simp
    change (List.foldl (fun s i => s ⊓ tk i) (start : Com I) l).2 ∩ {j} = _; rw [this]; simp
  · rintro ⟨g, -, q, h⟩
    have h₀ : Arr A A.toList := ⟨A.nodup_toList, by simp⟩
    obtain ⟨i, hi⟩ := N2.pivot_exists h0 (l := A.toList) (by simpa using hA)
    refine ⟨i, fun l hl => ?_⟩
    obtain ⟨j, hj⟩ := N2.pivot_exists h0 (l := l) (by rw [hl.2]; exact hA)
    have e1 := h _ h₀ i hi
    have e2 := h _ hl j hj
    rw [run_quiet q tk _ (ne _ h₀)] at e1
    rw [run_quiet q tk _ (ne _ hl), ← learnt_perm tk start (arr_perm h₀ hl), e1] at e2
    rwa [Set.singleton_injective e2]

/-- N2's order-freedom from the same criterion as N3's settling (`quiet_iff_two`): what is learned is the same in
every order, so the criterion shrinks to constancy. -/
theorem turn_settled_iff {F : Finset I → Prop} (hF : Up F) (h0 : ¬ F ∅) {A : Finset I} (hA : F A) :
    (∃ i, ∀ l, Arr A l → Pivot F l i) ↔
      ∃ a : Set I, ∀ l : {l // Arr A l}, {i | Pivot F l.1 i} = Set.univ ⊓ a := by
  rw [assertible_iff (L := Set I) (fun _ : {l // Arr A l} => Set.univ) fun l => {i | Pivot F l.1 i}]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨fun _ => Set.subset_univ _, fun l l' j hj => ?_⟩
    obtain rfl := N2.pivot_unique hF hj.2 (h _ l'.2); exact h _ l.2
  · rintro ⟨-, h⟩
    have h₀ : Arr A A.toList := ⟨A.nodup_toList, by simp⟩
    obtain ⟨i, hi⟩ := N2.pivot_exists h0 (l := A.toList) (by simpa using hA)
    exact ⟨i, fun l hl => h ⟨l, hl⟩ ⟨_, h₀⟩ ⟨trivial, hi⟩⟩

/-! ## B5. When no attribution is needed -/

/-- Verdicts name the turning bearer, over a class of possible conditions and all orders, iff every condition that
may hold is "`i` is present" for one and the same `i`. -/
theorem no_attribution_iff {𝒰 : Set (Finset I → Prop)} (h : ∀ F ∈ 𝒰, Up F ∧ ¬ F ∅) (A : Finset I) :
    (∃ i, ∀ F ∈ 𝒰, F A → ∀ l, Arr A l → Pivot F l i) ↔
      ∃ i, ∀ F ∈ 𝒰, F A → i ∈ A ∧ ∀ B ⊆ A, (F B ↔ i ∈ B) := by
  refine exists_congr fun i => forall₂_congr fun F hF => forall_congr' fun hA => ?_
  obtain ⟨up, h0⟩ := h F hF
  constructor
  · intro k
    obtain ⟨j, hj, e⟩ := (N2.order_free_iff up h0 hA).1 ⟨i, k⟩
    have h₀ : Arr A A.toList := ⟨A.nodup_toList, by simp⟩
    obtain ⟨M, hM, hm, hi⟩ := (N2.pivot_iff_support up A i).1 ⟨_, h₀, k _ h₀⟩
    have : ({j} : Finset I) = M := hm.2 _ (by simpa using (e M hM).1 hm.1) ((e _ (by simpa)).2 (by simp))
    rw [← this] at hi; simp at hi; exact hi ▸ ⟨hj, e⟩
  · rintro ⟨hi, e⟩ l hl
    obtain ⟨j, hj⟩ := (N2.order_free_iff up h0 hA).2 ⟨i, hi, e⟩
    obtain ⟨p, s, el, h1, h2⟩ := hj l hl
    have sub : insert j p.toFinset ⊆ A := by rw [← hl.2, el]; intro x; simp; tauto
    have e1 := (e _ sub).1 h2
    have e2 := fun k => h1 ((e _ ((Finset.subset_insert _ _).trans sub)).2 k)
    rcases Finset.mem_insert.1 e1 with rfl | k
    exacts [⟨p, s, el, h1, h2⟩, absurd k e2]

/-- Verdicts after every withdrawal of at most `k` premises follow from the verdict now iff all ground systems
that may be in force have the same minimal spoiling sets up to `k`. -/
theorem no_support_iff (𝒰 : Set (Set (Finset I))) (k : ℕ) :
    (∃ v : Finset I → Prop, ∀ 𝒢 ∈ 𝒰, 𝒢.Nonempty → ∀ T : Finset I, T.card ≤ k → (Removes 𝒢 T ↔ v T)) ↔
      ∀ 𝒢 ∈ 𝒰, ∀ ℋ ∈ 𝒰, 𝒢.Nonempty → ℋ.Nonempty → ∀ T : Finset I, T.card ≤ k →
        (Minimal (Removes 𝒢) T ↔ Minimal (Removes ℋ) T) := by
  constructor
  · rintro ⟨v, h⟩ 𝒢 h1 ℋ h2 n1 n2
    exact (verdict_law 𝒢 ℋ k).1 fun T hT => (h 𝒢 h1 n1 T hT).trans (h ℋ h2 n2 T hT).symm
  · intro h
    by_cases e : ∃ ℋ ∈ 𝒰, ℋ.Nonempty
    · obtain ⟨ℋ, h2, n2⟩ := e
      exact ⟨Removes ℋ, fun 𝒢 h1 n1 => (verdict_law 𝒢 ℋ k).2 (h 𝒢 h1 ℋ h2 n1 n2)⟩
    · exact ⟨fun _ => True, fun 𝒢 h1 n1 => absurd ⟨𝒢, h1, n1⟩ e⟩
end Bridge

/-- N4's exclusion (`no_coarse_account_for_both`) fails for joint grounds: `{0}` against `{0,1}, {0,2}` agree after
every withdrawal of one premise, and at the first the bearer is free of order. -/
theorem exclusion_fails : ∃ 𝒢 ℋ : List (Finset (Fin 3)), 𝒢 ≠ ℋ ∧ 𝒢 ≠ [] ∧ ℋ ≠ [] ∧
    (∀ T : Finset (Fin 3), T.card ≤ 1 → (credit 𝒢 T = none ↔ credit ℋ T = none)) ∧
    ∃ i, ∀ l, Arr Finset.univ l → Pivot (Cond {G | G ∈ 𝒢}) l i := by
  refine ⟨[{0}], [{0, 1}, {0, 2}], by decide, by decide, by decide, by decide, ?_⟩
  exact (N2.order_free_iff (cond_up _) (by simp [Cond]) (by simp [Cond])).2 ⟨0, by simp, fun B _ => by simp [Cond]⟩
end Y2
#print axioms Y2.assertible_iff
#print axioms Y2.quiet_iff_assertion
#print axioms Y2.quiet_iff_two
#print axioms Y2.one_occasion_closed
#print axioms Y2.split
#print axioms Y2.settling_iff
#print axioms Y2.script_coarse
#print axioms Y2.coarse_widen
#print axioms Y2.script_range
#print axioms Y2.script_iff_finite_answers
#print axioms Y2.which_situation
#print axioms Y2.guard_is_polar
#print axioms Y2.rivals_iff_bound
#print axioms Y2.one_answer
#print axioms Y2.no_canonical_concern
#print axioms Y2.odd_turns_twice
#print axioms Y2.first_turn_unique
#print axioms Y2.firstTurn_iff_pivot
#print axioms Y2.cond_up
#print axioms Y2.comp_mem
#print axioms Y2.pivot_comp
#print axioms Y2.arrange
#print axioms Y2.ground_fixes_bearer_iff
#print axioms Y2.bearer_fixes_ground_iff
#print axioms Y2.credit_none
#print axioms Y2.credit_comp
#print axioms Y2.verdict_law
#print axioms Y2.find_filter
#print axioms Y2.keep_answers
#print axioms Y2.keep_least
#print axioms Y2.pairs_bound
#print axioms Y2.keep_length
#print axioms Y2.order_partly_idle
#print axioms Y2.find_take
#print axioms Y2.first_law
#print axioms Y2.credit_singles
#print axioms Y2.sameAtDepth
#print axioms Y2.surv_congr
#print axioms Y2.arrester_eq
#print axioms Y2.barriers
#print axioms Y2.run_append
#print axioms Y2.run_quiet
#print axioms Y2.learnt_perm
#print axioms Y2.order_needs_open
#print axioms Y2.bear_elim
#print axioms Y2.bear_run
#print axioms Y2.arr_perm
#print axioms Y2.turn_open_act_open
#print axioms Y2.act_open_turn_settled
#print axioms Y2.settled_iff_quiet_act
#print axioms Y2.turn_settled_iff
#print axioms Y2.no_attribution_iff
#print axioms Y2.no_support_iff
#print axioms Y2.exclusion_fails
