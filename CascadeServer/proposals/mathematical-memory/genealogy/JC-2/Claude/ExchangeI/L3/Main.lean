import Mathlib

/-!
Hypotheses `H` are the situations one might be in.  A machine is used once: each test reports and
moves the state.  A set `K` of hypotheses is *resolved* when one adaptive strategy names the true
hypothesis whichever member of `K` it is.  We study the family of all resolvable sets.
-/

open Set

universe u

namespace Inquiry

/-! ## Machines, strategies, resolvable sets -/

/-- Adaptive strategies: finite depth, arbitrary branching. -/
inductive Strat (T O A : Type u) : Type u
  | answer (a : A) : Strat T O A
  | ask (t : T) (k : O → Strat T O A) : Strat T O A

namespace Strat
variable {T O A B : Type u}

/-- Sequencing: continue with a strategy depending on the answer. -/
def bind : Strat T O A → (A → Strat T O B) → Strat T O B
  | answer a, g => g a
  | ask t k, g => ask t fun o => (k o).bind g

def map (g : A → B) (p : Strat T O A) : Strat T O B := p.bind fun a => answer (g a)
end Strat

/-- A deterministic machine whose hypotheses are complete descriptions of its initial state. -/
structure Machine (H : Type u) where
  State : Type u
  Test : Type u
  Out : Type u
  init : H → State
  out : State → Test → Out
  next : State → Test → State

namespace Machine
variable {H A B : Type u} (M : Machine H)

def run : Strat M.Test M.Out A → M.State → A
  | .answer a, _ => a
  | .ask t k, s => run (k (M.out s t)) (M.next s t)

/-- The state in which a strategy leaves the machine. -/
def after : Strat M.Test M.Out A → M.State → M.State
  | .answer _, s => s
  | .ask t k, s => after (k (M.out s t)) (M.next s t)

/-- Law of sequence. -/
theorem run_bind (p : Strat M.Test M.Out A) (g : A → Strat M.Test M.Out B) (s : M.State) :
    M.run (p.bind g) s = M.run (g (M.run p s)) (M.after p s) := by
  induction p generalizing s with
  | answer a => rfl
  | ask t k ih => exact ih _ _

theorem run_map (g : A → B) (p : Strat M.Test M.Out A) (s : M.State) :
    M.run (p.map g) s = g (M.run p s) := by
  simp [Strat.map, run_bind, run]

/-- `K` is resolved: one strategy names the true hypothesis, whichever member of `K` it is.
`none` is "no verdict". -/
def Resolves (K : Set H) : Prop :=
  ∃ p : Strat M.Test M.Out (Option H), ∀ h ∈ K, M.run p (M.init h) = some h

/-- Resolution is the same as injectivity of some achievable report. -/
theorem resolves_of_injOn {K : Set H} (p : Strat M.Test M.Out A)
    (hp : InjOn (fun h => M.run p (M.init h)) K) : M.Resolves K := by
  classical
  refine ⟨p.map fun a => if e : ∃ h ∈ K, M.run p (M.init h) = a then some e.choose else none,
    fun h hh => ?_⟩
  have e : ∃ h' ∈ K, M.run p (M.init h') = M.run p (M.init h) := ⟨h, hh, rfl⟩
  rw [run_map, dite_eq_left e]
  exact congrArg some (hp e.choose_spec.1 hh e.choose_spec.2)

/-- A family of sets is *realized* by the machine if it is exactly the resolvable sets. -/
def Realizes (Δ : Set (Set H)) : Prop := ∀ K, M.Resolves K ↔ K ∈ Δ
end Machine

variable {H : Type u}

def Realizable (Δ : Set (Set H)) : Prop := ∃ M : Machine H, M.Realizes Δ

/-- `f` is a safe colouring for `Δ`: every set it separates belongs to `Δ`. -/
def Safe {C : Type*} (Δ : Set (Set H)) (f : H → C) : Prop := ∀ X, InjOn f X → X ∈ Δ

/-- Colours may be taken to be hypotheses. -/
theorem Safe.recolour {C : Type*} {Δ : Set (Set H)} {f : H → C} (hf : Safe Δ f) {K : Set H}
    (hK : InjOn f K) : ∃ g : H → H, InjOn g K ∧ Safe Δ g := by
  rcases isEmpty_or_nonempty H with hH | hH
  · exact ⟨id, injOn_id _, fun X _ => hf X fun x => (hH.false x).elim⟩
  · have key : ∀ h, f (Function.invFun f (f h)) = f h := fun h => Function.invFun_eq ⟨h, rfl⟩
    refine ⟨fun h => Function.invFun f (f h), fun x hx y hy e => hK hx hy ?_, fun X hX => hf X ?_⟩
    · have := congrArg f e; simpa [key] using this
    · intro x hx y hy e; exact hX hx hy (by simp [e])

/-! ## Representation theorem -/

/-- Realizable families are exactly the nonempty unions of partial-transversal families of
partitions.  Adaptivity and depth add nothing beyond the choice of one partition. -/
theorem realizable_iff {Δ : Set (Set H)} :
    Realizable Δ ↔ Δ.Nonempty ∧ ∀ K ∈ Δ, ∃ f : H → H, InjOn f K ∧ Safe Δ f := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨⟨∅, (hM ∅).1 ⟨.answer none, by simp⟩⟩, fun K hK => ?_⟩
    obtain ⟨p, hp⟩ := (hM K).2 hK
    have hs : Safe Δ fun h => M.run p (M.init h) :=
      fun X hX => (hM X).1 (M.resolves_of_injOn p hX)
    refine hs.recolour (K := K) fun x hx y hy e => ?_
    simp only [hp x hx, hp y hy] at e
    exact Option.some.inj e
  · rintro ⟨⟨K₀, h₀⟩, h⟩
    let M : Machine H :=
      { State := Option H, Test := {f : H → H // Safe Δ f}, Out := Option H, init := some
        out := fun s t => s.map t.1, next := fun _ _ => none }
    refine ⟨M, fun K => ⟨?_, fun hK => ?_⟩⟩
    · rintro ⟨p, hp⟩
      cases p with
      | answer a =>
        obtain ⟨f, -, hf⟩ := h K₀ h₀
        refine hf K fun x hx y hy _ => ?_
        exact Option.some.inj ((hp x hx).symm.trans (hp y hy))
      | ask t k =>
        refine t.2 K fun x hx y hy e => ?_
        have : M.run (.ask t k) (M.init x) = M.run (.ask t k) (M.init y) := by
          change M.run (k (some (t.1 x))) none = M.run (k (some (t.1 y))) none
          rw [e]
        rw [hp x hx, hp y hy] at this
        exact Option.some.inj this
    · obtain ⟨f, hf, hs⟩ := h K hK
      refine M.resolves_of_injOn (A := Option H) (.ask ⟨f, hs⟩ .answer) fun x hx y hy e => ?_
      exact hf hx hy (Option.some.inj e)

/-! ## Operations: alternatives, restriction, joint demand -/

theorem Realizable.union {Δ Γ : Set (Set H)} (h₁ : Realizable Δ) (h₂ : Realizable Γ) :
    Realizable (Δ ∪ Γ) := by
  rw [realizable_iff] at *
  refine ⟨h₁.1.inl, ?_⟩
  rintro K (hK | hK)
  · obtain ⟨f, a, b⟩ := h₁.2 K hK; exact ⟨f, a, fun X hX => .inl (b X hX)⟩
  · obtain ⟨f, a, b⟩ := h₂.2 K hK; exact ⟨f, a, fun X hX => .inr (b X hX)⟩

/-- Restriction of a family along a map of hypotheses. -/
def pull {G : Type u} (i : G → H) (Δ : Set (Set H)) : Set (Set G) := {X | i '' X ∈ Δ}

theorem Realizable.pull {G : Type u} {i : G → H} (hi : Function.Injective i) {Δ : Set (Set H)}
    (h : Realizable Δ) : Realizable (pull i Δ) := by
  rw [realizable_iff] at *
  obtain ⟨⟨K₀, h₀⟩, h⟩ := h
  constructor
  · obtain ⟨f, -, hf⟩ := h K₀ h₀
    exact ⟨∅, hf _ (by simp)⟩
  · intro K hK
    obtain ⟨f, hf, hs⟩ := h _ hK
    refine Safe.recolour (f := f ∘ i) (fun X hX => hs _ ?_) (hf.comp hi.injOn (mapsTo_image _ _))
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    exact congrArg i (hX hx hy e)

theorem pull_comp {F G : Type u} (j : F → G) (i : G → H) (Δ : Set (Set H)) :
    pull (i ∘ j) Δ = pull j (pull i Δ) := by
  ext X; simp [pull, image_image]

/-- Exchange: a new hypothesis can be admitted at the price of at most one old one. -/
def Exchange (Δ : Set (Set H)) : Prop :=
  ∀ K ∈ Δ, ∀ s, insert s K ∈ Δ ∨ ∃ k ∈ K, insert s (K \ {k}) ∈ Δ

theorem Realizable.exchange {Δ : Set (Set H)} (h : Realizable Δ) : Exchange Δ := by
  intro K hK s
  obtain ⟨f, hf, hs⟩ := (realizable_iff.1 h).2 K hK
  by_cases hk : ∃ k ∈ K, f k = f s
  · obtain ⟨k, hk, e⟩ := hk
    refine .inr ⟨k, hk, hs _ ?_⟩
    rintro x (rfl | ⟨hx, hx'⟩) y (rfl | ⟨hy, hy'⟩) exy
    · rfl
    · exact (hy' (hf hy hk (exy.symm.trans e.symm))).elim
    · exact (hx' (hf hx hk (exy.trans e.symm))).elim
    · exact hf hx hy exy
  · push Not at hk
    refine .inl (hs _ ?_)
    rintro x (rfl | hx) y (rfl | hy) exy
    · rfl
    · exact (hk y hy exy.symm).elim
    · exact (hk x hx exy).elim
    · exact hf hx hy exy

/-- Transversals of the partition into fibres of `f`. -/
def transversals {C : Type*} (f : H → C) : Set (Set H) := {X | InjOn f X}

theorem realizable_transversals {C : Type*} (f : H → C) : Realizable (transversals f) := by
  refine realizable_iff.2 ⟨⟨∅, injOn_empty f⟩, fun K hK => Safe.recolour (f := f) ?_ hK⟩
  exact fun _ h => h

/-- Joint demand fails: sets resolved by both of two machines need not be the sets resolved by
any one machine. -/
theorem inter_not_realizable : ∃ Δ Γ : Set (Set (Fin 3)),
    Realizable Δ ∧ Realizable Γ ∧ ¬ Realizable (Δ ∩ Γ) := by
  let f : Fin 3 → Fin 2 := ![0, 1, 0]
  let g : Fin 3 → Fin 2 := ![0, 1, 1]
  refine ⟨transversals f, transversals g, realizable_transversals f, realizable_transversals g,
    fun h => ?_⟩
  have h01 : ({0, 1} : Set (Fin 3)) ∈ transversals f ∩ transversals g := by
    constructor <;>
    · rintro x (rfl | rfl) y (rfl | rfl) e <;> first | rfl | (simp [f, g] at e)
  have no02 : ∀ X ∈ transversals f ∩ transversals g, (0 : Fin 3) ∈ X → (2 : Fin 3) ∉ X :=
    fun X hX a b => absurd (hX.1 a b rfl) (by decide)
  have no12 : ∀ X ∈ transversals f ∩ transversals g, (1 : Fin 3) ∈ X → (2 : Fin 3) ∉ X :=
    fun X hX a b => absurd (hX.2 a b rfl) (by decide)
  rcases h.exchange _ h01 2 with h | ⟨k, rfl | rfl, h⟩
  · exact no02 _ h (by simp) (by simp)
  · exact no12 _ h (by simp) (by simp)
  · exact no02 _ h (by simp) (by simp)

/-! ## Undisturbing machines: pairs decide everything -/

theorem Machine.after_eq {A : Type u} (M : Machine H) (hM : ∀ s t, M.next s t = s)
    (p : Strat M.Test M.Out A) (s : M.State) : M.after p s = s := by
  induction p with
  | answer a => rfl
  | ask t k ih => simp only [after, hM]; exact ih _

theorem undisturbing_pairs (M : Machine H) (hM : ∀ s t, M.next s t = s) {K : Set H}
    (hK : K.Finite) (h : ∀ x ∈ K, ∀ y ∈ K, M.Resolves {x, y}) : M.Resolves K := by
  classical
  have key : ∀ P : Finset (H × H), (∀ q ∈ P, M.Resolves {q.1, q.2}) →
      ∃ p : Strat M.Test M.Out (List (Option H)), ∀ q ∈ P,
        M.run p (M.init q.1) = M.run p (M.init q.2) → q.1 = q.2 := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact fun _ => ⟨.answer [], by simp⟩
    | insert q P _ ih =>
      intro hP
      obtain ⟨p, hp⟩ := ih fun r hr => hP r (Finset.mem_insert_of_mem hr)
      obtain ⟨p', hp'⟩ := hP q (Finset.mem_insert_self _ _)
      refine ⟨p'.bind fun a => p.map (a :: ·), fun r hr e => ?_⟩
      simp only [Machine.run_bind, Machine.run_map, M.after_eq hM, List.cons.injEq] at e
      rcases Finset.mem_insert.1 hr with rfl | hr
      · rw [hp' _ (by simp), hp' _ (by simp)] at e
        exact Option.some.inj e.1
      · exact hp r hr e.2
  obtain ⟨p, hp⟩ := key (hK.toFinset ×ˢ hK.toFinset) (by
    intro q hq; simp at hq; exact h _ hq.1 _ hq.2)
  exact M.resolves_of_injOn p fun x hx y hy e => hp (x, y) (by simp [hx, hy]) e

/-- With disturbance no bounded amount of joint evidence suffices: every proper set of
hypotheses may be resolvable and the whole set not. -/
theorem realizable_proper [Nontrivial H] : Realizable {K : Set H | K ≠ univ} := by
  classical
  refine realizable_iff.2 ⟨⟨∅, (empty_ne_univ : (∅ : Set H) ≠ univ)⟩, fun K hK => ?_⟩
  obtain ⟨h, hh⟩ := (ne_univ_iff_exists_notMem K).1 hK
  obtain ⟨k, hk⟩ := exists_ne h
  refine ⟨Function.update id h k, fun x hx y hy e => ?_, fun X hX e => ?_⟩
  · have hx' : x ≠ h := fun e => hh (e ▸ hx)
    have hy' : y ≠ h := fun e => hh (e ▸ hy)
    simpa [hx', hy'] using e
  · subst e
    exact hk (hX (mem_univ k) (mem_univ h) (by simp [hk]))

/-! ## Matroids are families of resolvable sets -/

/-- For an independent set `I` of a finitary matroid there is a colouring separating `I` all of
whose loopless transversals are independent: colour `e` by the first stage of a well-ordered
base whose span contains `e`. -/
theorem matroid_colouring (M : Matroid H) [M.Finitary] {I : Set H} (hI : M.Indep I) :
    ∃ f : H → H, InjOn f I ∧ ∀ X, (∀ x ∈ X, M.Indep {x}) → InjOn f X → M.Indep X := by
  classical
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  let r : H → H → Prop := WellOrderingRel
  have wo : IsWellOrder H r := WellOrderingRel.isWellOrder
  let _ : LinearOrder H := linearOrderOfSTO r
  have wf : WellFounded (fun a b : H => a < b) := (wo.wf : WellFounded r)
  let S : H → Set H := fun e => {b | b ∈ B ∧ e ∈ M.closure (B ∩ Iic b)}
  have hS : ∀ e, M.Indep {e} → (S e).Nonempty := by
    intro e he
    have heE : e ∈ M.closure B := by rw [hB.closure_eq]; exact he.subset_ground rfl
    obtain ⟨F, hFB, hF, -, heF⟩ := M.exists_mem_finite_closure_of_mem_closure heE
    have hne : F.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl
      exact (M.indep_singleton.1 he).not_isLoop heF
    obtain ⟨b, hb, hmax⟩ := hF.exists_maximal hne
    refine ⟨b, hFB hb, M.closure_subset_closure (show F ⊆ B ∩ Iic b from fun x hx => ⟨hFB hx, ?_⟩) heF⟩
    exact (le_total x b).elim id fun h => hmax hx h
  let f : H → H := fun e => if h : (S e).Nonempty then wf.min (S e) h else e
  have hfS : ∀ e, M.Indep {e} → f e ∈ S e := by
    intro e he; simp only [f, dite_eq_left (hS e he)]; exact WellFounded.min_mem _ _ _
  have hfmin : ∀ e, M.Indep {e} → ∀ b ∈ S e, f e ≤ b := by
    intro e he b hb; simp only [f, dite_eq_left (hS e he)]
    exact not_lt.1 (WellFounded.not_lt_min _ _ hb)
  -- an element is not spanned by the part of the base strictly before its colour
  have hlt : ∀ e, M.Indep {e} → e ∉ M.closure (B ∩ Iio (f e)) := by
    intro e he hmem
    obtain ⟨F, hFB, hF, -, heF⟩ := M.exists_mem_finite_closure_of_mem_closure hmem
    have hne : F.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl
      exact (M.indep_singleton.1 he).not_isLoop heF
    obtain ⟨b, hb, hmax⟩ := hF.exists_maximal hne
    have : b ∈ S e := ⟨(hFB hb).1, M.closure_subset_closure (show F ⊆ B ∩ Iic b from fun x hx => ⟨(hFB hx).1,
      (le_total x b).elim id fun h => hmax hx h⟩) heF⟩
    exact absurd (hfmin e he b this) (not_le.2 (hFB hb).2)
  have hfix : ∀ e ∈ B, f e = e := by
    intro e he
    have hi : M.Indep {e} := hB.indep.subset (singleton_subset_iff.2 he)
    have h1 : f e ≤ e := hfmin e hi e ⟨he, M.mem_closure_of_mem' ⟨he, le_refl e⟩
      (hB.subset_ground he)⟩
    refine h1.eq_of_not_lt fun h2 => ?_
    have h3 := (hfS e hi).2
    exact hB.indep.notMem_closure_sdiff_of_mem he
      (M.closure_subset_closure (show B ∩ Iic (f e) ⊆ B \ {e} from fun x hx => ⟨hx.1, fun e' => absurd (lt_of_le_of_lt hx.2 h2)
        (by rw [mem_singleton_iff.1 e']; exact lt_irrefl _)⟩) h3)
  refine ⟨f, fun x hx y hy e => ?_, fun X hl hX => ?_⟩
  · rwa [hfix x (hIB hx), hfix y (hIB hy)] at e
  · refine Matroid.Finitary.indep_of_forall_finite X fun J hJX hJ => ?_
    -- finite transversals, by induction on size, removing an element of greatest colour
    have main : ∀ n : ℕ, ∀ J : Finset H, J.card = n → (J : Set H) ⊆ X → M.Indep (J : Set H) := by
      intro n
      induction n with
      | zero => intro J hJ _; rw [Finset.card_eq_zero.1 hJ]; simp
      | succ n ih =>
        intro J hJ hJX
        have hne : J.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨x, hx, hmax⟩ := J.exists_max_image f hne
        have h1 := ih (J.erase x) (by rw [Finset.card_erase_of_mem hx]; omega)
          (fun y hy => hJX (Finset.mem_of_mem_erase hy))
        have hsub : ((J.erase x : Finset H) : Set H) ⊆ M.closure (B ∩ Iio (f x)) := by
          intro y hy
          have hy' := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
          have hyX := hJX (Finset.mem_coe.2 hy'.2)
          have hlt' : f y < f x := lt_of_le_of_ne (hmax y hy'.2)
            fun e => hy'.1 (hX hyX (hJX (Finset.mem_coe.2 hx)) e)
          exact M.closure_subset_closure
            (show B ∩ Iic (f y) ⊆ B ∩ Iio (f x) from fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hlt'⟩) (hfS y (hl y hyX)).2
        have hxX := hJX (Finset.mem_coe.2 hx)
        have hxn : x ∉ M.closure ((J.erase x : Finset H) : Set H) := fun h =>
          hlt x (hl x hxX) (M.closure_subset_closure_of_subset_closure hsub h)
        have := (h1.insert_indep_iff (e := x)).2
          (.inl ⟨(hl x hxX).subset_ground rfl, hxn⟩)
        rwa [← Finset.coe_insert, Finset.insert_erase hx] at this
    have := main _ hJ.toFinset rfl (by simpa using hJX)
    simpa using this

/-- Every loopless finitary matroid is the resolvability family of a disturbing machine. -/
theorem matroid_realizable (M : Matroid H) [M.Finitary] (hM : ∀ e, M.Indep {e}) :
    Realizable {I | M.Indep I} := by
  refine realizable_iff.2 ⟨⟨∅, M.empty_indep⟩, fun K hK => ?_⟩
  obtain ⟨f, hf, h⟩ := matroid_colouring M hK
  exact ⟨f, hf, fun X hX => h X (fun x _ => hM x) hX⟩

/-! ## Matroids are the hereditarily realizable families -/

/-- Hypotheses that can still be admitted next to `L`. -/
abbrev LinkVertex (Δ : Set (Set H)) (L : Set H) : Type u := {v : H // v ∉ L ∧ insert v L ∈ Δ}

/-- What can be resolved in addition to the standing hypotheses `L`. -/
def link (Δ : Set (Set H)) (L : Set H) : Set (Set (LinkVertex Δ L)) :=
  {X | L ∪ Subtype.val '' X ∈ Δ}

theorem link_exchange {Δ : Set (Set H)} (hd : ∀ X ∈ Δ, ∀ Y ⊆ X, Y ∈ Δ) {L K : Set H} {s : H}
    (h : Exchange (link Δ L)) (hK : L ∪ K ∈ Δ) (hLK : Disjoint L K) (hs : s ∉ L)
    (hsL : insert s L ∈ Δ) :
    L ∪ insert s K ∈ Δ ∨ ∃ k ∈ K, L ∪ insert s (K \ {k}) ∈ Δ := by
  have hv : ∀ k ∈ K, k ∉ L ∧ insert k L ∈ Δ := fun k hk =>
    ⟨fun h => disjoint_left.1 hLK h hk, hd _ hK _ (insert_subset (.inr hk) subset_union_left)⟩
  let K' : Set (LinkVertex Δ L) := Subtype.val ⁻¹' K
  have im : Subtype.val '' K' = K := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · exact fun hx => ⟨⟨x, hv x hx⟩, hx, rfl⟩
  have hK' : K' ∈ link Δ L := by simpa [link, im] using hK
  rcases h K' hK' ⟨s, hs, hsL⟩ with h | ⟨k, hk, h⟩
  · left; simpa only [link, mem_ofPred_eq, image_insert_eq, im] using h
  · refine .inr ⟨k, hk, ?_⟩
    simpa only [link, mem_ofPred_eq, image_insert_eq, image_sdiff Subtype.val_injective, im,
      image_singleton] using h

theorem hereditary_iff_matroid [Finite H] {Δ : Set (Set H)} (hne : Δ.Nonempty)
    (hd : ∀ X ∈ Δ, ∀ Y ⊆ X, Y ∈ Δ) :
    (∀ L ∈ Δ, Realizable (link Δ L)) ↔
      ∃ M : Matroid H, M.E = univ ∧ ∀ I, M.Indep I ↔ I ∈ Δ := by
  classical
  constructor
  · intro h
    have ex : ∀ L ∈ Δ, Exchange (link Δ L) := fun L hL => (h L hL).exchange
    have aug : ∀ n : ℕ, ∀ I J : Set H, I ∈ Δ → J ∈ Δ → (I \ J).ncard = n → I.ncard < J.ncard →
        ∃ e ∈ J, e ∉ I ∧ insert e I ∈ Δ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro I J hI hJ hn hlt
        obtain ⟨j, hjJ, hjI⟩ : ∃ j ∈ J, j ∉ I := by
          by_contra hc; push Not at hc
          exact absurd (ncard_le_ncard hc (toFinite I)) (not_le.2 hlt)
        have e1 := link_exchange hd (L := I ∩ J) (K := I \ J) (s := j)
          (ex _ (hd _ hI _ inter_subset_left)) (by rwa [inter_union_sdiff])
          (disjoint_left.2 fun x hx hx' => hx'.2 hx.2) (fun hx => hjI hx.1)
          (hd _ hJ _ (insert_subset hjJ inter_subset_right))
        rcases e1 with e1 | ⟨i, hi, e1⟩
        · refine ⟨j, hjJ, hjI, ?_⟩
          rwa [union_insert, inter_union_sdiff] at e1
        · -- swap `i` for `j`, then use the induction hypothesis
          have hI₁ : insert j (I \ {i}) ∈ Δ := by
            convert e1 using 1
            ext x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
            have := hi.2
            constructor
            · rintro (rfl | ⟨a, b⟩)
              · simp
              · by_cases hx : x ∈ J <;> simp [a, b, hx]
            · rintro (⟨a, b⟩ | rfl | ⟨⟨a, _⟩, b⟩)
              · exact .inr ⟨a, fun e => this (e ▸ b)⟩
              · exact .inl rfl
              · exact .inr ⟨a, b⟩
          have hij : i ≠ j := fun e => hjI (e ▸ hi.1)
          have hc₁ : (insert j (I \ {i})).ncard = I.ncard := by
            rw [ncard_insert_of_notMem (show j ∉ I \ {i} from fun h => hjI h.1),
              ncard_sdiff_singleton_add_one hi.1]
          have hlt₁ : (insert j (I \ {i}) \ J).ncard < n := by
            rw [← hn]
            refine ncard_lt_ncard (t := I \ J) ⟨?_, fun h => ?_⟩ (toFinite _)
            · rintro x ⟨rfl | ⟨hx, _⟩, hxJ⟩
              · exact (hxJ hjJ).elim
              · exact ⟨hx, hxJ⟩
            · rcases (h hi).1 with e | e
              · exact hij e
              · exact e.2 rfl
          obtain ⟨j₂, hj₂, hn₂, e2⟩ := ih _ hlt₁ _ J hI₁ hJ rfl (by rw [hc₁]; exact hlt)
          have hj₂j : j₂ ≠ j := fun e => hn₂ (.inl e)
          have hj₂i : j₂ ≠ i := fun e => hi.2 (e ▸ hj₂)
          have hj₂I : j₂ ∉ I := fun e => hn₂ (.inr ⟨e, hj₂i⟩)
          have hins : insert i (I \ {i}) = I := insert_sdiff_self_of_mem hi.1
          have e3 := link_exchange hd (L := I \ {i}) (K := {j₂, j}) (s := i)
            (ex _ (hd _ hI _ sdiff_subset))
            (hd _ e2 _ (by intro x; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto))
            (disjoint_left.2 fun x hx hx' => by
              rcases hx' with rfl | rfl
              · exact hj₂I hx.1
              · exact hjI hx.1)
            (fun h => h.2 rfl) (by rwa [hins])
          rcases e3 with e3 | ⟨k, rfl | rfl, e3⟩
          · refine ⟨j, hjJ, hjI, hd _ e3 _ ?_⟩
            intro x; simp only [mem_insert_iff, mem_union, mem_sdiff, mem_singleton_iff]; tauto
          · refine ⟨j, hjJ, hjI, hd _ e3 _ ?_⟩
            rintro x (rfl | hx)
            · exact .inr (.inr ⟨by simp, hj₂j.symm⟩)
            · by_cases hxi : x = i
              · exact .inr (.inl hxi)
              · exact .inl ⟨hx, hxi⟩
          · refine ⟨j₂, hj₂, hj₂I, hd _ e3 _ ?_⟩
            rintro x (rfl | hx)
            · exact .inr (.inr ⟨by simp, hj₂j⟩)
            · by_cases hxi : x = i
              · exact .inr (.inl hxi)
              · exact .inl ⟨hx, hxi⟩
    refine ⟨(IndepMatroid.ofFinite (E := univ) finite_univ (· ∈ Δ) ?_ ?_ ?_ ?_).matroid, rfl, ?_⟩
    · exact hne.elim fun X hX => hd X hX ∅ (empty_subset X)
    · exact fun I J hJ hIJ => hd J hJ I hIJ
    · exact fun I J hI hJ h => aug _ I J hI hJ rfl h
    · exact fun I _ => subset_univ I
    · intro I; simp
  · rintro ⟨M, hE, hM⟩ L hL
    have : Finite M.E := inferInstance
    have : M.Finite := ⟨toFinite _⟩
    have hLi := (hM L).2 hL
    refine realizable_iff.2 ⟨⟨∅, by simpa [link] using hL⟩, fun K hK => ?_⟩
    have ind : ∀ X : Set (LinkVertex Δ L), (M.contract L).Indep (Subtype.val '' X) ↔
        X ∈ link Δ L := by
      intro X
      rw [hLi.contract_indep_iff, hM, union_comm]
      refine ⟨fun h => h.2, fun h => ⟨disjoint_left.2 ?_, h⟩⟩
      rintro _ ⟨x, _, rfl⟩ hx; exact x.2.1 hx
    obtain ⟨f, hf, hs⟩ := matroid_colouring (M.contract L) ((ind K).2 hK)
    refine Safe.recolour (f := fun v : LinkVertex Δ L => f v) (fun X hX => (ind X).1 (hs _ ?_ ?_)) ?_
    · rintro _ ⟨x, _, rfl⟩
      rw [← image_singleton, ind]
      simpa [link] using x.2.2
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e; exact congrArg _ (hX hx hy e)
    · exact fun x hx y hy e => Subtype.ext (hf ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ e)

/-! ## Hidden variables: nondeterministic machines resolve arbitrary families -/

/-- A machine whose reports and moves are only constrained, never determined, by the state. -/
structure NMachine (H : Type u) where
  State : Type u
  Test : Type u
  Out : Type u
  init : H → State
  step : State → Test → Set (Out × State)
  total : ∀ s t, (step s t).Nonempty

/-- Every run of the strategy from `s` ends in the answer `a`. -/
def NMachine.Sure {A : Type u} (M : NMachine H) : Strat M.Test M.Out A → M.State → A → Prop
  | .answer b, _, a => b = a
  | .ask t k, s, a => ∀ o s', (o, s') ∈ M.step s t → Sure M (k o) s' a

def NMachine.Resolves (M : NMachine H) (K : Set H) : Prop :=
  ∃ p : Strat M.Test M.Out (Option H), ∀ h ∈ K, M.Sure p (M.init h) (some h)

theorem nondeterministic_universal {Δ : Set (Set H)} (hd : ∀ X ∈ Δ, ∀ Y ⊆ X, Y ∈ Δ)
    (hs : ∀ X : Set H, X.Subsingleton → X ∈ Δ) :
    ∃ M : NMachine H, ∀ K, M.Resolves K ↔ K ∈ Δ := by
  let M : NMachine H :=
    { State := Option H, Test := {F : Set H // F ∈ Δ}, Out := Option H, init := some
      step := fun s F => {q | q.2 = none ∧ ∀ h, s = some h → h ∈ F.1 → q.1 = some h}
      total := by
        rintro (_ | h) F
        · exact ⟨(none, none), rfl, by simp⟩
        · exact ⟨(some h, none), rfl, by rintro _ ⟨⟩ _; rfl⟩ }
  have dead : ∀ (p : Strat M.Test M.Out (Option H)) (a b), M.Sure p none a → M.Sure p none b →
      a = b := by
    intro p
    induction p with
    | answer c => intro a b h h'; exact h.symm.trans h'
    | ask t k ih =>
      intro a b h h'
      exact ih none a b (h none none ⟨rfl, by simp⟩) (h' none none ⟨rfl, by simp⟩)
  refine ⟨M, fun K => ⟨?_, fun hK => ⟨.ask ⟨K, hK⟩ .answer, ?_⟩⟩⟩
  · rintro ⟨p, hp⟩
    cases p with
    | answer a =>
      exact hs K fun x hx y hy => Option.some.inj ((hp x hx).symm.trans (hp y hy))
    | ask F k =>
      by_cases hKF : K ⊆ F.1
      · exact hd _ F.2 _ hKF
      · obtain ⟨z, hz, hzF⟩ := not_subset.1 hKF
        have hz' : ∀ o, M.Sure (k o) none (some z) := fun o =>
          hp z hz o none ⟨rfl, by rintro _ ⟨⟩ h; exact (hzF h).elim⟩
        have : ∀ x ∈ K, x = z := fun x hx => Option.some.inj (dead _ _ _
          (hp x hx (some x) none ⟨rfl, by rintro _ ⟨⟩ _; rfl⟩) (hz' (some x)))
        exact hs K fun x hx y hy => (this x hx).trans (this y hy).symm
  · intro h hh o s' ho
    exact ho.2 h rfl hh

/-! ## No bounded local law: an infinite family of minimal obstructions -/

/-- Three anchors and a chain. -/
inductive V (m : ℕ) : Type
  | a | b | c
  | x (i : Fin m)

/-- The unresolvable triples. -/
inductive Bad (m : ℕ) : V m → V m → V m → Prop
  | ab (i) : Bad m .a .b (.x i)
  | link (i j : Fin m) (h : i.1 + 1 = j.1) : Bad m (.x i) (.x j) .c
  | first (i : Fin m) (h : i.1 = 0) : Bad m .a .c (.x i)
  | last (i : Fin m) (h : i.1 + 1 = m) : Bad m .b .c (.x i)

/-- At most three hypotheses, containing no unresolvable triple. -/
def Chain (m : ℕ) : Set (Set (V m)) :=
  {X | X.encard ≤ 3 ∧ ∀ p q r, Bad m p q r → p ∈ X → q ∈ X → r ∈ X → False}

theorem chain_not_realizable {m : ℕ} (hm : 0 < m) : ¬ Realizable (Chain m) := by
  intro h
  have hK : ({.a, .b, .c} : Set (V m)) ∈ Chain m := by
    refine ⟨(encard_insert_le _ _).trans ?_, ?_⟩
    · rw [encard_pair (by simp)]; norm_num
    · rintro _ _ _ (_ | _ | _ | _) h1 h2 h3 <;> simp_all
  obtain ⟨f, hf, hs⟩ := (realizable_iff.1 h).2 _ hK
  have hab : f .a ≠ f .b := fun e => by cases hf (by simp) (by simp) e
  have hac : f .a ≠ f .c := fun e => by cases hf (by simp) (by simp) e
  have hbc : f .b ≠ f .c := fun e => by cases hf (by simp) (by simp) e
  have bad : ∀ p q r, Bad m p q r → f p ≠ f q → f p ≠ f r → f q ≠ f r → False := by
    intro p q r hb h1 h2 h3
    refine (hs {p, q, r} ?_).2 p q r hb (by simp) (by simp) (by simp)
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) e <;> first | rfl | (exfalso; tauto)
  -- the chain is forced to keep the colour of `a`, contradicting its last triple
  have hall : ∀ n (hn : n < m), f (.x ⟨n, hn⟩) = f .a := by
    intro n
    induction n with
    | zero =>
      intro hn
      by_contra hc
      have h1 := bad _ _ _ (.first ⟨0, hn⟩ rfl)
      have h2 := bad _ _ _ (.ab ⟨0, hn⟩)
      by_cases e : f (.x ⟨0, hn⟩) = f .c
      · exact h2 hab (Ne.symm hc) (by rw [e]; exact hbc)
      · exact h1 hac (Ne.symm hc) (Ne.symm e)
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      by_contra hc
      have h1 := bad _ _ _ (.link ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl)
      have h2 := bad _ _ _ (.ab ⟨n + 1, hn⟩)
      rw [hi] at h1
      by_cases e : f (.x ⟨n + 1, hn⟩) = f .c
      · exact h2 hab (Ne.symm hc) (by rw [e]; exact hbc)
      · exact h1 (Ne.symm hc) hac e
  have hl := hall (m - 1) (by omega)
  refine bad _ _ _ (.last ⟨m - 1, by omega⟩ (by simp; omega)) hbc ?_ ?_
  · rw [hl]; exact hab.symm
  · rw [hl]; exact hac.symm

/-- A colouring with values `p, q, r` that separates them and leaves no unresolvable triple
avoiding `v` with three colours. -/
def Good (m : ℕ) (v p q r : V m) : Prop :=
  ∃ f : V m → V m, f p ≠ f q ∧ f p ≠ f r ∧ f q ≠ f r ∧ (∀ h, f h = p ∨ f h = q ∨ f h = r) ∧
    ∀ s t u, Bad m s t u → s ≠ v → t ≠ v → u ≠ v → f s = f t ∨ f s = f u ∨ f t = f u

theorem Good.swap₁ {m : ℕ} {v p q r : V m} : Good m v p q r → Good m v q p r := by
  rintro ⟨f, a, b, c, d, e⟩
  exact ⟨f, a.symm, c, b, fun h => by have := d h; tauto, e⟩

theorem Good.swap₂ {m : ℕ} {v p q r : V m} : Good m v p q r → Good m v p r q := by
  rintro ⟨f, a, b, c, d, e⟩
  exact ⟨f, b, a, c.symm, fun h => by have := d h; tauto, e⟩

/-- Colouring by a table. -/
def tab {m : ℕ} (A B C : V m) (g : Fin m → V m) : V m → V m
  | .a => A | .b => B | .c => C | .x i => g i

def V.rank {m : ℕ} : V m → ℕ
  | .a => 0 | .b => 1 | .c => 2 | .x i => 3 + i.1

theorem V.rank_inj {m : ℕ} : ∀ {p q : V m}, p.rank = q.rank → p = q := by
  rintro (_ | _ | _ | i) (_ | _ | _ | j) h <;> simp only [V.rank] at h <;>
    first | rfl | omega | (congr 1; exact Fin.ext (by omega))

/-- Finiteness of `V m` through its rank. -/
def V.rank' {m : ℕ} (p : V m) : Fin (m + 3) :=
  ⟨p.rank, by rcases p with _ | _ | _ | i <;> simp only [V.rank] <;> omega⟩

theorem V.rank'_inj {m : ℕ} : Function.Injective (V.rank' (m := m)) :=
  fun _ _ h => V.rank_inj (congrArg Fin.val h)

macro "colour" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [tab]; (try split_ifs) <;> simp_all [Fin.ext_iff] <;> omega
  · simp only [tab]; (try split_ifs) <;> simp_all [Fin.ext_iff] <;> omega
  · simp only [tab]; (try split_ifs) <;> simp_all [Fin.ext_iff] <;> omega
  · rintro (_ | _ | _ | k) <;> simp only [tab] <;> (try split_ifs) <;> simp_all
  · rintro _ _ _ (_ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) h1 h2 h3 <;> simp only [tab] <;>
      (try split_ifs) <;> simp_all [Fin.ext_iff] <;> omega))

theorem good_of_lt {m : ℕ} (hm : 3 ≤ m) {v p q r : V m} (hp : p ≠ v) (hq : q ≠ v) (hr : r ≠ v)
    (h₁ : p.rank < q.rank) (h₂ : q.rank < r.rank) (hb : ¬ Bad m p q r)
    (hb' : ¬ Bad m q r p) : Good m v p q r := by
  rcases p with _ | _ | _ | i <;> rcases q with _ | _ | _ | j <;> rcases r with _ | _ | _ | k <;>
    simp only [V.rank] at h₁ h₂ <;> first | omega | skip
  · -- a b c
    rcases v with _ | _ | _ | w <;> try contradiction
    refine ⟨tab .a .b .c fun i => if i.1 < w.1 then .a else .b, ?_⟩
    colour
  · exact (hb (.ab k)).elim
  · -- a c x
    have hk : k.1 ≠ 0 := fun h => hb (.first k h)
    by_cases hl : k.1 + 1 = m ∧ v ≠ .b
    · rcases v with _ | _ | _ | w <;> try simp at hl hp hq
      have hw : w.1 ≠ k.1 := fun h => hr (by rw [Fin.ext h])
      refine ⟨tab .a (.x k) .c fun i => if i.1 < w.1 then .a else .x k, ?_⟩
      colour
    · refine ⟨tab .a .a .c fun i => if i = k then .x k else .c, ?_⟩
      colour
  · -- a x x
    by_cases hadj : j.1 + 1 = k.1
    · by_cases hl : k.1 + 1 = m
      · refine ⟨tab .a .a (.x k) fun i => if i = j then .x j else .x k, ?_⟩
        colour
      · refine ⟨tab .a .a (.x j) fun i => if i = k then .x k else .x j, ?_⟩
        colour
    · refine ⟨tab .a .a .a fun i => if i = j then .x j else if i = k then .x k else .a, ?_⟩
      colour
  · -- b c x
    have hk : k.1 + 1 ≠ m := fun h => hb (.last k h)
    by_cases hl : k.1 = 0 ∧ v ≠ .a
    · rcases v with _ | _ | _ | w <;> try simp at hl hp hq
      have hw : w.1 ≠ k.1 := fun h => hr (by rw [Fin.ext h])
      refine ⟨tab (.x k) .b .c fun i => if i.1 < w.1 then .x k else .b, ?_⟩
      colour
    · refine ⟨tab .b .b .c fun i => if i = k then .x k else .c, ?_⟩
      colour
  · -- b x x
    by_cases hadj : j.1 + 1 = k.1
    · by_cases hl : k.1 + 1 = m
      · refine ⟨tab .b .b (.x k) fun i => if i = j then .x j else .x k, ?_⟩
        colour
      · refine ⟨tab .b .b (.x j) fun i => if i = k then .x k else .x j, ?_⟩
        colour
    · refine ⟨tab .b .b .b fun i => if i = j then .x j else if i = k then .x k else .b, ?_⟩
      colour
  · -- c x x
    have hadj : j.1 + 1 ≠ k.1 := fun h => hb' (.link j k h)
    refine ⟨tab .c .c .c fun i => if i = j then .x j else if i = k then .x k else .c, ?_⟩
    colour
  · -- x x x
    refine ⟨tab (.x j) (.x j) (.x j) fun l =>
      if l = i then .x i else if l = k then .x k else .x j, ?_⟩
    colour

theorem good_of_mem {m : ℕ} (hm : 3 ≤ m) {v p q r : V m} (hp : p ≠ v) (hq : q ≠ v) (hr : r ≠ v)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (h : ({p, q, r} : Set (V m)) ∈ Chain m) :
    Good m v p q r := by
  have nb : ∀ s t u, s ∈ ({p, q, r} : Set (V m)) → t ∈ ({p, q, r} : Set (V m)) →
      u ∈ ({p, q, r} : Set (V m)) → ¬ Bad m s t u := fun s t u a b c d => h.2 s t u d a b c
  have e1 := fun e => hpq (V.rank_inj e)
  have e2 := fun e => hpr (V.rank_inj e)
  have e3 := fun e => hqr (V.rank_inj e)
  rcases lt_or_gt_of_ne e1 with h1 | h1 <;> rcases lt_or_gt_of_ne e2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne e3 with h3 | h3 <;> first | omega | skip
  · exact good_of_lt hm hp hq hr h1 h3 (nb _ _ _ (by simp) (by simp) (by simp))
      (nb _ _ _ (by simp) (by simp) (by simp))
  · exact (good_of_lt hm hp hr hq h2 h3 (nb _ _ _ (by simp) (by simp) (by simp))
      (nb _ _ _ (by simp) (by simp) (by simp))).swap₂
  · exact (good_of_lt hm hr hp hq h2 h1 (nb _ _ _ (by simp) (by simp) (by simp))
      (nb _ _ _ (by simp) (by simp) (by simp))).swap₁.swap₂
  · exact (good_of_lt hm hq hp hr h1 h2 (nb _ _ _ (by simp) (by simp) (by simp))
      (nb _ _ _ (by simp) (by simp) (by simp))).swap₁
  · exact (good_of_lt hm hq hr hp h3 h2 (nb _ _ _ (by simp) (by simp) (by simp))
      (nb _ _ _ (by simp) (by simp) (by simp))).swap₂.swap₁
  · exact (good_of_lt hm hr hq hp h3 h1 (nb _ _ _ (by simp) (by simp) (by simp))
      (nb _ _ _ (by simp) (by simp) (by simp))).swap₁.swap₂.swap₁

theorem Bad.distinct {m : ℕ} {p q r : V m} (h : Bad m p q r) : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  rcases h with _ | ⟨i, j, h⟩ | _ | _ <;> simp [Fin.ext_iff]
  omega

theorem safe_of_colours {m : ℕ} {v p q r : V m} (f : V m → V m)
    (hr : ∀ h, f h = p ∨ f h = q ∨ f h = r)
    (hb : ∀ s t u, Bad m s t u → s ≠ v → t ≠ v → u ≠ v → f s = f t ∨ f s = f u ∨ f t = f u) :
    Safe (pull Subtype.val (Chain m)) (fun h : {u : V m // u ≠ v} => f h) := by
  intro X hX
  have inj : InjOn f (Subtype.val '' X) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e; exact congrArg _ (hX hx hy e)
  constructor
  · rw [← inj.encard_image]
    refine (encard_le_encard (t := {p, q, r}) ?_).trans ?_
    · rintro _ ⟨x, _, rfl⟩; exact hr x
    · refine (encard_insert_le _ _).trans ?_
      refine (add_le_add_left (encard_insert_le _ _) 1).trans ?_
      rw [encard_singleton]; norm_num
  · intro s t u hbad hs ht hu
    have ne : ∀ z ∈ Subtype.val '' X, z ≠ v := by rintro _ ⟨z, _, rfl⟩; exact z.2
    obtain ⟨d1, d2, d3⟩ := hbad.distinct
    rcases hb s t u hbad (ne _ hs) (ne _ ht) (ne _ hu) with e | e | e
    · exact d1 (inj hs ht e)
    · exact d2 (inj hs hu e)
    · exact d3 (inj ht hu e)

/-- Removing any one hypothesis from the chain makes the family realizable. -/
theorem chain_delete_realizable {m : ℕ} (hm : 3 ≤ m) (v : V m) :
    Realizable (pull (Subtype.val : {u : V m // u ≠ v} → V m) (Chain m)) := by
  classical
  refine realizable_iff.2 ⟨⟨∅, by simp [pull, Chain]⟩, fun K hK => ?_⟩
  -- it is enough to colour with at most three colours
  suffices h : ∃ (p q r : V m) (f : V m → V m), InjOn f (Subtype.val '' K) ∧
      (∀ h, f h = p ∨ f h = q ∨ f h = r) ∧
      ∀ s t u, Bad m s t u → s ≠ v → t ≠ v → u ≠ v → f s = f t ∨ f s = f u ∨ f t = f u by
    obtain ⟨p, q, r, f, hf, h1, h2⟩ := h
    exact (safe_of_colours f h1 h2).recolour
      fun x hx y hy e => Subtype.ext (hf ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ e)
  have ne : ∀ z ∈ Subtype.val '' K, z ≠ v := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hK' : Subtype.val '' K ∈ Chain m := hK
  generalize Subtype.val '' K = L at hK' ne
  have small : ∀ p q : V m, L ⊆ {p, q} → ∃ (p q r : V m) (f : V m → V m), InjOn f L ∧
      (∀ h, f h = p ∨ f h = q ∨ f h = r) ∧
      ∀ s t u, Bad m s t u → s ≠ v → t ≠ v → u ≠ v → f s = f t ∨ f s = f u ∨ f t = f u := by
    intro p q hL
    refine ⟨p, q, q, fun h => if h = p then p else q, fun x hx y hy e => ?_, fun h => ?_,
      fun s t u _ _ _ _ => ?_⟩
    · rcases hL hx with rfl | rfl <;> rcases hL hy with rfl | rfl <;> grind
    · by_cases h' : h = p <;> simp [h']
    · grind
  have fin : L.Finite := finite_of_encard_le_coe (k := 3) hK'.1
  have hc : L.ncard ≤ 3 := by
    have := hK'.1; rw [← fin.cast_ncard_eq] at this; exact_mod_cast this
  interval_cases hn : L.ncard
  · rw [ncard_eq_zero fin] at hn; subst hn; exact small .a .a (empty_subset _)
  · obtain ⟨p, rfl⟩ := ncard_eq_one.1 hn; exact small p p (by simp)
  · obtain ⟨p, q, -, rfl⟩ := ncard_eq_two.1 hn; exact small p q subset_rfl
  · obtain ⟨p, q, r, a, b, c, rfl⟩ := ncard_eq_three.1 hn
    obtain ⟨f, a', b', c', d, e⟩ := good_of_mem hm (ne p (by simp)) (ne q (by simp))
      (ne r (by simp)) a b c hK'
    refine ⟨p, q, r, f, ?_, d, e⟩
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) exy <;>
      first | rfl | exact absurd exy (by assumption) | exact absurd exy.symm (by assumption)

/-- No finite list of forbidden subfamilies, and no axiom testing boundedly many hypotheses at a
time, characterizes realizability, even when at most three hypotheses are ever resolved. -/
theorem no_bounded_test (N : ℕ) : ∃ (H : Type) (Δ : Set (Set H)), Finite H ∧
    (∀ X ∈ Δ, X.encard ≤ 3) ∧ (∀ X ∈ Δ, ∀ Y ⊆ X, Y ∈ Δ) ∧ ¬ Realizable Δ ∧
    ∀ W : Set H, W.encard ≤ N → Realizable (pull (Subtype.val : W → H) Δ) := by
  refine ⟨V (N + 3), Chain (N + 3), Finite.of_injective V.rank' V.rank'_inj, fun X hX => hX.1,
    fun X hX Y hY => ⟨(encard_le_encard hY).trans hX.1, fun p q r hb a b c =>
      hX.2 p q r hb (hY a) (hY b) (hY c)⟩, chain_not_realizable (by omega), fun W hW => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
    by_contra hc; push Not at hc
    have h1 : (range (V.x : Fin (N + 3) → V (N + 3))).encard ≤ N :=
      (encard_le_encard fun x _ => hc x).trans hW
    rw [← image_univ, InjOn.encard_image (fun x _ y _ e => by cases e; rfl), encard_univ] at h1
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
    have : N + 3 ≤ N := by exact_mod_cast h1
    omega
  have := (chain_delete_realizable (by omega) v).pull
    (i := fun w : W => (⟨w.1, fun e => hv (e ▸ w.2)⟩ : {u : V (N + 3) // u ≠ v}))
    (fun x y e => Subtype.ext (congrArg (fun z => z.1) e))
  convert this using 1
  ext X; simp only [pull, mem_ofPred_eq, image_image]

/-- Exchange is necessary but not sufficient. -/
theorem exchange_not_sufficient : ∃ (H : Type) (Δ : Set (Set H)), Finite H ∧ Δ.Nonempty ∧
    (∀ X ∈ Δ, ∀ Y ⊆ X, Y ∈ Δ) ∧ Exchange Δ ∧ ¬ Realizable Δ := by
  obtain ⟨H, Δ, hf, h3, hd, hn, hW⟩ := no_bounded_test 4
  refine ⟨H, Δ, hf, ?_, hd, fun K hK s => ?_, hn⟩
  · obtain ⟨X, hX⟩ := ((realizable_iff.1 (hW ∅ (by simp))).1); exact ⟨_, hX⟩
  · have hc : (insert s K).encard ≤ (4 : ℕ) := (encard_insert_le _ _).trans
      ((add_le_add_left (h3 K hK) 1).trans (by norm_num))
    have im : Subtype.val '' (Subtype.val ⁻¹' K : Set ↥(insert s K)) = K := by
      rw [Subtype.image_preimage_coe]; simp
    have hK' : (Subtype.val ⁻¹' K : Set ↥(insert s K)) ∈ pull Subtype.val Δ := by
      simpa only [pull, mem_ofPred_eq, im] using hK
    rcases (hW _ hc).exchange _ hK' ⟨s, mem_insert s K⟩ with h | ⟨k, hk, h⟩
    · left; simpa only [pull, mem_ofPred_eq, image_insert_eq, im] using h
    · refine .inr ⟨k, hk, ?_⟩
      simpa only [pull, mem_ofPred_eq, image_insert_eq, image_sdiff Subtype.val_injective, im,
        image_singleton] using h

end Inquiry

open Inquiry
#print axioms Machine.run_bind
#print axioms realizable_iff
#print axioms Realizable.exchange
#print axioms Realizable.union
#print axioms Realizable.pull
#print axioms inter_not_realizable
#print axioms undisturbing_pairs
#print axioms realizable_proper
#print axioms matroid_realizable
#print axioms hereditary_iff_matroid
#print axioms nondeterministic_universal
#print axioms chain_not_realizable
#print axioms chain_delete_realizable
#print axioms no_bounded_test
#print axioms exchange_not_sufficient
