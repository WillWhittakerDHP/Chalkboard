import XC2
import XL2
import XL4

/-! # Three conditions for settling two questions together, compared; and the case of one given pair.
`XC2`, `XL2`, `XL4` are unchanged compiled copies of the three fixed `Main.lean` files. -/

set_option autoImplicit false

namespace X1
open C2 Regret Regret.Sys Regret.Strat
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Model disagreements)

/-! ## 1. One given pair, for arbitrary reductions -/
section Pair
universe u
variable {S : Type u} {R : Red S} {G H : Set S} {s : S}

/-- An answer that, once reached, is never lost by a further reduction. -/
def Kept (R : Red S) (G : Set S) : Prop := ∀ s ∈ G, ∀ U, R s U → ∀ u ∈ U, u ∈ G

/-- The reductions after which `H` can still be settled, whatever the outcome. -/
def keeping (R : Red S) (H : Set S) : Red S := fun s U => R s U ∧ ∀ u ∈ U, Cov R H u

/-- **Given pair.** If `G` is kept, `G` and `H` are settled together from `s` iff `H` can be settled and `G`
can be settled by steps none of which forfeits `H`. -/
theorem pair_iff (hG : Kept R G) : Cov R (G ∩ H) s ↔ Cov R H s ∧ Cov (keeping R H) G s := by
  constructor
  · refine fun h => ⟨h.mono Set.inter_subset_right, ?_⟩
    induction h with
    | done h => exact .done h.1
    | step U hU k ih => exact .step U ⟨hU, fun u hu => (k u hu).mono Set.inter_subset_right⟩ ih
  · rintro ⟨h, k⟩
    induction k with
    | @done s g =>
      induction h with
      | done h => exact .done ⟨g, h⟩
      | step U hU _ ih => exact .step U hU fun u hu => ih u hu (hG _ g U hU u hu)
    | step U hU _ ih => exact .step U hU.1 fun u hu => ih u hu (hU.2 u hu)

/-- Which question is protected while the other is pursued does not matter. -/
theorem pair_symm (hG : Kept R G) (hH : Kept R H) :
    (Cov R H s ∧ Cov (keeping R H) G s) ↔ (Cov R G s ∧ Cov (keeping R G) H s) := by
  rw [← pair_iff hG, ← pair_iff hH, Set.inter_comm]

/-- `Kept` cannot be dropped: 0 → 1 → 2, with goals `{1}` and `{2}`. -/
theorem pair_needs_kept : let R : Red ℕ := fun s U => s < 2 ∧ U = {s + 1}
    Cov R {2} 0 ∧ Cov (keeping R {2}) {1} 0 ∧ ¬ Cov R ({1} ∩ {2}) 0 := by
  intro R
  have h1 : Cov R {2} 1 := .step {2} ⟨by omega, rfl⟩ fun _ h => .done h
  refine ⟨.step {1} ⟨by omega, rfl⟩ (by rintro _ rfl; exact h1),
    .step {1} ⟨⟨by omega, rfl⟩, by rintro _ rfl; exact h1⟩ fun _ h => .done h, ?_⟩
  rw [not_cov_iff]
  refine ⟨Set.univ, trivial, Set.disjoint_left.2 ?_, ?_⟩
  · rintro x - ⟨h, k⟩
    have h : x = 1 := h
    have k : x = 2 := k
    omega
  · rintro t - _ ⟨_, rfl⟩; exact ⟨_, rfl, trivial⟩

/-- The pair is settled together *wherever* each is settled, iff there is no commitment trap: a nonempty set of
positions where both are open, not both answered, and every step that leaves both open can stay in the set. -/
theorem pair_everywhere_iff (R : Red S) (G H : Set S) :
    (∀ s, Cov R G s → Cov R H s → Cov R (G ∩ H) s) ↔
      ∀ D : Set S, (∀ s ∈ D, Cov R G s ∧ Cov R H s ∧ s ∉ G ∩ H) →
        (∀ s ∈ D, ∀ U, R s U → (∀ u ∈ U, Cov R G u ∧ Cov R H u) → ∃ u ∈ U, u ∈ D) → D = ∅ := by
  constructor
  · intro h D h1 h2
    refine Set.eq_empty_iff_forall_notMem.2 fun s hs => ?_
    have k := h s (h1 s hs).1 (h1 s hs).2.1
    induction k with
    | done k => exact (h1 _ hs).2.2 k
    | step U hU k ih =>
      obtain ⟨u, hu, hd⟩ := h2 _ hs U hU fun u hu =>
        ⟨(k u hu).mono Set.inter_subset_left, (k u hu).mono Set.inter_subset_right⟩
      exact ih u hu hd
  · intro h s hG hH
    by_contra hn
    have := h {s | (Cov R G s ∧ Cov R H s) ∧ ¬ Cov R (G ∩ H) s}
      (fun s hs => ⟨hs.1.1, hs.1.2, fun k => hs.2 (.done k)⟩) (fun s hs U hU k => by
        by_contra hc
        exact hs.2 (.step U hU fun u hu => by_contra fun hx => hc ⟨u, hu, k u hu, hx⟩))
    exact Set.eq_empty_iff_forall_notMem.1 this s ⟨⟨hG, hH⟩, hn⟩

end Pair

/-! ## 2. `Local`, for tracked positions, says that no test changes anything -/
section LocalCollapse
variable {X E Y : Type*}

theorem follow {M : Model X E Y} {G : Set (Set (X × X))} {K : Set (X × X)}
    (h : Cov (withDown (tracks M)) G K) {o : X} : ∀ {u}, (o, u) ∈ K → ∃ v ∈ G, ∃ u', (o, u') ∈ v := by
  induction h with
  | done h => exact fun hu => ⟨_, h, _, hu⟩
  | step U hU _ ih =>
    intro u hu
    rcases hU with ⟨e, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ih (track M _ e (M.read e u)) ⟨M.read e u, rfl⟩
        (show (o, M.effect e u) ∈ track M _ e (M.read e u) from ⟨u, hu, rfl, rfl⟩)
    · exact ih w rfl (hw hu)

/-- The hypothesis of `C2.adaptive_pair` holds exactly for tests that leave every state alone. -/
theorem local_tracks_iff (M : Model X E Y) : Local (tracks M) ↔ ∀ e x, M.effect e x = x := by
  refine ⟨fun h e x => ?_, tracks_local_of_no_effect⟩
  obtain ⟨v, ⟨hv, _, ⟨y, rfl⟩, hy⟩, u', hu⟩ := follow (h {(x, x)} _ ⟨e, rfl⟩ _ le_rfl) (o := x) rfl
  obtain ⟨w, hw, -, h2⟩ := hy hu
  have h1 : (x, u') = (x, x) := hv hu
  have h3 : (x, w) = (x, x) := hw
  simp only [Prod.mk.injEq, true_and] at h1 h3
  subst h1 h3; exact h2

end LocalCollapse

/-! ## 3. L2's systems in C2's terms -/
section Bridge
variable {S T R A B : Type} (M : Sys S T R)

def model : Model S T R := ⟨M.rep, M.nxt⟩

/-- Tracked positions all of whose origins have a common acceptable answer. -/
def common (Q : S → A → Prop) : Set (Set (S × S)) := {K | ∃ a, ∀ p ∈ K, Q p.1 a}

theorem solvable_iff_cov (Q : S → A → Prop) (P : Set S) :
    M.Solvable Q P ↔ Cov (tracks (model M)) (common Q) (start (· ∈ P)) := by
  have key : ∀ K : Set (S × S), (∃ σ : Strat T R A, ∀ p ∈ K, Q p.1 (M.eval σ p.2)) ↔
      Cov (tracks (model M)) (common Q) K := by
    intro K
    constructor
    · rintro ⟨σ, h⟩
      induction σ generalizing K with
      | ret a => exact .done ⟨a, h⟩
      | ask t c ih =>
        refine .step _ ⟨t, rfl⟩ ?_
        rintro _ ⟨r, rfl⟩
        refine ih r _ ?_
        rintro ⟨o, _⟩ ⟨u, hu, rfl, rfl⟩
        exact h _ hu
    · intro h
      induction h with
      | done h => exact h.elim fun a h => ⟨.ret a, h⟩
      | step U hU _ ih =>
        obtain ⟨t, rfl⟩ := hU
        choose c hc using fun r => ih _ ⟨r, rfl⟩
        exact ⟨.ask t c, fun p hp => hc (M.rep t p.2) (p.1, M.nxt t p.2) ⟨p.2, hp, rfl, rfl⟩⟩
  rw [← key]
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    rintro ⟨o, u⟩ ⟨ho, hu⟩
    obtain rfl : u = o := hu
    exact h _ ho
  · exact fun ⟨σ, h⟩ => ⟨σ, fun s hs => h (s, s) ⟨hs, rfl⟩⟩

theorem common_both (Q : S → A → Prop) (Q' : S → B → Prop) :
    common (both Q Q') = common Q ∩ common Q' := by
  ext K
  exact ⟨fun ⟨a, h⟩ => ⟨⟨a.1, fun p hp => (h p hp).1⟩, ⟨a.2, fun p hp => (h p hp).2⟩⟩,
    fun ⟨⟨a, h⟩, ⟨b, k⟩⟩ => ⟨(a, b), fun p hp => ⟨h p hp, k p hp⟩⟩⟩

/-- Answers about the original situation are kept, whatever the tests do. -/
theorem common_kept (Q : S → A → Prop) : Kept (tracks (model M)) (common Q) := by
  rintro K ⟨a, h⟩ _ ⟨t, rfl⟩ _ ⟨r, rfl⟩
  exact ⟨a, fun p ⟨u, hu, _⟩ => h (p.1, u) hu⟩

/-- The given-pair law for L2's questions: any promise, any tests, several acceptable answers allowed. -/
theorem both_iff_keeping (Q : S → A → Prop) (Q' : S → B → Prop) (P : Set S) :
    M.Solvable (both Q Q') P ↔ M.Solvable Q' P ∧
      Cov (keeping (tracks (model M)) (common Q')) (common Q) (start (· ∈ P)) := by
  rw [solvable_iff_cov, solvable_iff_cov, common_both, pair_iff (common_kept M Q)]

/-- L2's single-valued questions are exactly the corpus's adaptive plans, as used by C2. -/
theorem solvable_iff_adaptive [Nonempty A] (q : S → A) (P : Set S) :
    M.Solvable (fun s x => x = q s) P ↔ (model M).adaptive (disagreements (· ∈ P) q) := by
  rw [solvable_iff_cov, adaptive_iff_tracks]
  have : common (fun s x => x = q s) = answered q := by
    ext K
    refine ⟨fun ⟨a, h⟩ p hp p' hp' => (h p hp).symm.trans (h p' hp'), fun h => ?_⟩
    rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨Classical.arbitrary A, by simp⟩
    · exact ⟨q p.1, fun p' hp' => h p hp p' hp'⟩
  rw [this]

variable {M}

theorem joint (σ : Strat T R A) : ∀ k : List R → Strat T R B, ∃ ρ : Strat T R (A × B),
    ∀ s, M.eval ρ s = (M.eval σ s, M.eval (σ.log.bind k) s) := by
  induction σ with
  | ret a => exact fun k => ⟨(k []).bind fun b => .ret (a, b), fun s => by rw [eval_bind]; rfl⟩
  | ask t c ih =>
    intro k
    choose ρ hρ using fun r => ih r fun l => k (r :: l)
    refine ⟨.ask t ρ, fun s => ?_⟩
    simp only [Sys.eval, hρ, Strat.log, Strat.bind, bind_assoc]

theorem eval_of_log (σ : Strat T R A) : ∀ {a b}, M.eval σ.log a = M.eval σ.log b → M.eval σ a = M.eval σ b := by
  induction σ with
  | ret a => intros; rfl
  | ask t c ih =>
    intro a b h
    simp only [Strat.log, Sys.eval, eval_bind] at h ⊢
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [← h1] at h2 ⊢
    exact ih _ h2

/-- The same law in L2's words: some way of settling `Q` leaves `Q'` solvable.  L2's `Lossless` demands this of
*every* inquiry and every `Q'`. -/
theorem both_iff_after (Q : S → A → Prop) (Q' : S → B → Prop) (P : Set S) :
    M.Solvable (both Q Q') P ↔
      ∃ σ : Strat T R A, (∀ s ∈ P, Q s (M.eval σ s)) ∧ M.SolvableAfter σ Q' P := by
  classical
  constructor
  · rintro ⟨τ, h⟩
    have e1 : ∀ s, M.eval (τ.bind fun x => .ret x.1) s = (M.eval τ s).1 := fun s => by rw [eval_bind]; rfl
    have hl : ∀ a b, M.eval (τ.bind fun x => .ret x.1).log a = M.eval (τ.bind fun x => .ret x.1).log b →
        M.eval τ a = M.eval τ b := by
      have : ∀ τ : Strat T R (A × B), (τ.bind fun x => (.ret x.1 : Strat T R A)).log = τ.log := by
        intro τ; induction τ with
        | ret a => rfl
        | ask t c ih => simp only [Strat.bind, Strat.log, ih]
      rw [this]; exact fun a b => eval_of_log τ
    refine ⟨τ.bind fun x => .ret x.1, fun s hs => by rw [e1]; exact (h s hs).1, ?_⟩
    rcases P.eq_empty_or_nonempty with rfl | ⟨s0, _⟩
    · exact ⟨fun _ => τ.bind fun x => .ret x.2, by simp⟩
    refine ⟨fun l => .ret (if H : ∃ s ∈ P, M.eval (τ.bind fun x => .ret x.1).log s = l
      then (M.eval τ H.choose).2 else (M.eval τ s0).2), fun s hs => ?_⟩
    have H : ∃ s' ∈ P, M.eval (τ.bind fun x => .ret x.1).log s' = M.eval (τ.bind fun x => .ret x.1).log s :=
      ⟨s, hs, rfl⟩
    rw [eval_bind]
    simp only [Sys.eval, dite_eq_left H]
    rw [hl _ _ H.choose_spec.2]; exact (h s hs).2
  · rintro ⟨σ, h, k, hk⟩
    obtain ⟨ρ, hρ⟩ := joint (M := M) σ k
    exact ⟨ρ, fun s hs => by rw [hρ]; exact ⟨h s hs, hk s hs⟩⟩

/-! ## 4. A sufficient condition for a pair: one side can be settled by tests that can be undone -/

/-- After `t` and any report, some inquiry leads back to a situation indistinguishable from the one before. -/
def Undoable (M : Sys S T R) (t : T) : Prop :=
  ∀ r, ∃ β : Strat T R Unit, ∀ s, M.rep t s = r → M.Same (M.fin β (M.nxt t s)) s

def Uses (D : T → Prop) : Strat T R A → Prop
  | .ret _ => True
  | .ask t c => D t ∧ ∀ r, Uses D (c r)

theorem undo_first (σ : Strat T R A) (h : Uses (Undoable M) σ) (τ : Strat T R B) :
    ∃ ρ : Strat T R (A × B), ∀ s, M.eval ρ s = (M.eval σ s, M.eval τ s) := by
  induction σ generalizing τ with
  | ret a => exact ⟨τ.bind fun b => .ret (a, b), fun s => by rw [eval_bind]; rfl⟩
  | ask t c ih =>
    choose β hβ using h.1
    choose ρ hρ using fun r => ih r (h.2 r) ((β r).bind fun _ => τ)
    refine ⟨.ask t ρ, fun s => ?_⟩
    simp only [Sys.eval, hρ, eval_bind, (hβ _ s rfl).eval τ]

/-- If `Q` is settled using undoable tests only, it is settled together with every solvable `Q'`, on any promise and
however destructive the tests that `Q'` needs. -/
theorem both_of_undoable {Q : S → A → Prop} {Q' : S → B → Prop} {P : Set S}
    (h : ∃ σ : Strat T R A, Uses (Undoable M) σ ∧ ∀ s ∈ P, Q s (M.eval σ s)) (k : M.Solvable Q' P) :
    M.Solvable (both Q Q') P := by
  obtain ⟨σ, hu, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := k
  obtain ⟨ρ, hρ⟩ := undo_first σ hu τ
  exact ⟨ρ, fun s hs => by rw [hρ]; exact ⟨hσ s hs, hτ s hs⟩⟩

def again (t : T) : ℕ → Strat T R Unit
  | 0 => .ret ()
  | n + 1 => .ask t fun _ => again t n

theorem undoable_of_no_effect {t : T} (h : ∀ s, M.nxt t s = s) : Undoable M t :=
  fun _ => ⟨.ret (), fun s _ => by rw [h]; exact fun _ => rfl⟩

/-- On finitely many situations a test that permutes them is undoable, whatever the other tests do. -/
theorem undoable_of_injective [Finite S] {t : T} (h : Function.Injective (M.nxt t)) : Undoable M t := by
  let p : Equiv.Perm S := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h)
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite p)
  have hβ : ∀ m s, M.fin (again t m) s = (p ^ m) s := by
    intro m; induction m with
    | zero => intro s; rfl
    | succ m ih => intro s; rw [pow_succ]; exact ih _
  refine fun _ => ⟨again t (n - 1), fun s _ => ?_⟩
  have : M.fin (again t (n - 1)) (M.nxt t s) = s := by
    rw [hβ]; change (p ^ (n - 1)) (p s) = s
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hn, hp]; rfl
  rw [this]; exact fun _ => rfl

theorem lossless_of_undoable (h : ∀ t, Undoable M t) : M.Lossless := by
  intro t a b r e
  obtain ⟨β, hβ⟩ := h t (M.rep t a)
  have key : ∀ (β : Strat T R Unit) {x y}, M.Same x y → M.Same (M.fin β x) (M.fin β y) := by
    intro β; induction β with
    | ret _ => exact fun h => h
    | ask t c ih => intro x y h; simp only [Sys.fin]; rw [h.rep t]; exact ih _ (h.nxt t)
  exact ((hβ a rfl).symm.trans (key β e)).trans (hβ b r.symm)

/-- No effect gives free conjunction on every promise, finite or not. -/
theorem freeConj_of_no_effect (h : ∀ t s, M.nxt t s = s) (P : Set S) : M.FreeConj P := by
  rintro A B Q Q' ⟨σ, hσ⟩ k
  refine both_of_undoable ⟨σ, ?_, hσ⟩ k
  clear hσ
  induction σ with
  | ret _ => trivial
  | ask t c ih => exact ⟨undoable_of_no_effect (h t), ih⟩

theorem local_lossless (h : Local (tracks (model M))) : M.Lossless :=
  lossless_of_undoable fun t => undoable_of_no_effect ((local_tracks_iff _).1 h t)

theorem local_freeConj (h : Local (tracks (model M))) (P : Set S) : M.FreeConj P :=
  freeConj_of_no_effect ((local_tracks_iff _).1 h) P

end Bridge

/-! ## 5. L4's worlds as L2's systems: the two criteria are one -/
section Worlds
open Begin
variable {S A : Type} (W : World S A)

/-- `none` looks, `some a` makes the change `a` and reports nothing. -/
def sys : Sys S (Option A) Bool where
  rep t s := t.elim (W.mark s) fun _ => false
  nxt t s := t.elim s fun a => W.act a s

theorem sys_same {a b : S} : (sys W).Same a b ↔ W.Same a b := by
  constructor
  · intro h w
    induction w generalizing a b with
    | nil => exact h.rep none
    | cons c w ih => exact ih (h.nxt (some c))
  · intro h w
    induction w generalizing a b with
    | nil => rfl
    | cons t w ih =>
      rw [out_cons, out_cons]
      cases t with
      | none => exact congrArg₂ _ (h []) (ih h)
      | some c => exact congrArg₂ _ rfl (ih (h.act c))

def toStrat : Plan A → Strat (Option A) Bool (List Bool)
  | .stop => .ret []
  | .look k => .ask none fun b => (toStrat (k b)).bind fun l => .ret (b :: l)
  | .move a e => .ask (some a) fun _ => toStrat e

def toPlan {B : Type} : Strat (Option A) Bool B → Plan A
  | .ret _ => .stop
  | .ask none c => .look fun b => toPlan (c b)
  | .ask (some a) c => .move a (toPlan (c false))

theorem alike_of_eval (e : Plan A) : ∀ {s t}, (sys W).eval (toStrat e) s = (sys W).eval (toStrat e) t → W.Alike e s t := by
  induction e with
  | stop => intros; trivial
  | look k ih =>
    intro s t h
    simp only [toStrat, Sys.eval, eval_bind] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have h1 : W.mark s = W.mark t := h1
    refine ⟨h1, ih _ ?_⟩
    change (sys W).eval (toStrat (k (W.mark s))) s = (sys W).eval (toStrat (k (W.mark t))) t at h2
    rwa [← h1] at h2
  | move a e ih => exact fun h => ih h

theorem eval_of_alike {B : Type} (σ : Strat (Option A) Bool B) :
    ∀ {s t}, W.Alike (toPlan σ) s t → (sys W).eval σ s = (sys W).eval σ t := by
  induction σ with
  | ret b => intros; rfl
  | ask t c ih =>
    intro x y h
    cases t with
    | none =>
      have h1 : W.mark x = W.mark y := h.1
      change (sys W).eval (c (W.mark x)) x = (sys W).eval (c (W.mark y)) y
      rw [← h1]; exact ih _ h.2
    | some a => exact ih false h

theorem which_iff_master : W.Settleable W.Which ↔ (sys W).Master Set.univ := by
  constructor
  · rintro ⟨e, h⟩
    exact ⟨_, toStrat e, fun a ha b hb k => (sys_same W).2 (not_not.1 (h a ha b hb (alike_of_eval W e k)))⟩
  · rintro ⟨B, σ, h⟩
    exact ⟨toPlan σ, fun a ha b hb k hq => hq ((sys_same W).1 (h a ha b hb (eval_of_alike W σ k)))⟩

/-- L4's conjunction law for demands and L2's for arbitrary questions hold in the same finite worlds. -/
theorem conj_iff_freeConj [Finite S] :
    (∀ Q R, W.Settleable Q → W.Settleable R → W.Settleable fun s t => Q s t ∨ R s t) ↔
      (sys W).FreeConj Set.univ := by
  rw [W.conj_iff_which, which_iff_master, freeConj_iff_master Set.finite_univ]

theorem lossless_agree : (sys W).Lossless ↔ W.Lossless := by
  constructor
  · exact fun h a s t e => (sys_same W).1 (h (some a) s t rfl ((sys_same W).2 e))
  · intro h t a b _ e
    cases t with
    | none => exact e
    | some c => exact (sys_same W).2 (h c a b ((sys_same W).1 e))

end Worlds

/-! ## 6. Separating examples -/

/-- Lossless, not `Local`: a test that swaps the two situations. -/
def swap : Sys Bool Unit Bool := ⟨fun _ s => s, fun _ s => !s⟩
theorem swap_separates : swap.Lossless ∧ ¬ Local (tracks (model swap)) :=
  ⟨lossless_of_injective fun _ => Bool.not_injective, fun h => by
    simpa [model, swap] using (local_tracks_iff _).1 h () true⟩

/-- Conjunction free on every finite promise, not lossless: L2's `kill`. -/
theorem kill_separates : (∀ P : Set (Option Bool), kill.FreeConj P) ∧ ¬ kill.Lossless :=
  ⟨fun P => (freeConj_iff_master (Set.toFinite P)).2 (by
    obtain ⟨B, σ, h⟩ := kill_master
    exact ⟨B, σ, fun a _ b _ => h a trivial b trivial⟩), kill_not_lossless⟩

/-- Infinitely many bits, each readable without effect. -/
def bits : Sys (ℕ → Bool) ℕ Bool := ⟨fun n s => s n, fun _ s => s⟩
/-- On an infinite promise free conjunction does not give one inquiry that settles everything. -/
theorem bits_separates : bits.FreeConj Set.univ ∧ ¬ bits.Master Set.univ := by
  refine ⟨freeConj_of_no_effect (fun _ _ => rfl) _, ?_⟩
  rintro ⟨B, σ, h⟩
  have key : ∀ σ : Strat ℕ Bool B, ∃ N, ∀ n ≥ N, bits.eval σ (fun k => decide (k = n)) = bits.eval σ fun _ => false := by
    intro σ; induction σ with
    | ret b => exact ⟨0, fun _ _ => rfl⟩
    | ask t c ih =>
      obtain ⟨N, hN⟩ := ih false
      refine ⟨N + t + 1, fun n hn => ?_⟩
      have : decide (t = n) = false := by simp; omega
      simp only [Sys.eval, bits, this]
      exact hN n (by omega)
  obtain ⟨N, hN⟩ := key σ
  have := h _ trivial _ trivial (hN N le_rfl) [N]
  simp [bits] at this

/-- Two bits and a delay.  `inl (x, y, n)`: either bit can be read at once, after which the other appears only when
the delay has run out.  `inr (z, n)`: waiting for `z`. -/
def rival : Sys ((Bool × Bool × ℕ) ⊕ (Bool × ℕ)) Bool (Bool ⊕ Option Bool) where
  rep c s := match s with
    | .inl (x, y, _) => .inl (if c then x else y)
    | .inr (z, n) => .inr (if n = 0 then some z else none)
  nxt c s := match s with
    | .inl (x, y, n) => .inr (if c then y else x, n)
    | .inr (z, n) => .inr (z, n - 1)

theorem rival_wait : ∀ (n m : ℕ) (b c : Bool), rival.Same (.inr (b, n)) (.inr (c, m)) → b = c ∧ n = m := by
  intro n; induction n with
  | zero =>
    intro m b c h
    have := h.rep true
    by_cases hm : m = 0 <;> simp_all [rival]
  | succ n ih =>
    intro m b c h
    have r := h.rep true
    cases m with
    | zero => simp [rival] at r
    | succ m =>
      have := ih m b c (by simpa [rival] using h.nxt true)
      exact ⟨this.1, by rw [this.2]⟩

theorem rival_lossless : rival.Lossless := by
  rintro t (⟨x, y, n⟩ | ⟨z, n⟩) (⟨x', y', m⟩ | ⟨z', m⟩) r e
  · obtain ⟨h1, rfl⟩ := rival_wait _ _ _ _ e
    have : (x, y, n) = (x', y', n) := by cases t <;> simp_all [rival]
    rw [this]; exact fun _ => rfl
  · simp [rival] at r
  · simp [rival] at r
  · obtain ⟨rfl, h⟩ := rival_wait _ _ _ _ e
    have : n = m := by
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [rival, hn, hm] at r <;> omega
    subst this; exact fun _ => rfl

/-- `Lossless` gives free conjunction on finite promises only. -/
theorem rival_separates : rival.Lossless ∧ ¬ rival.FreeConj (Set.range Sum.inl) := by
  refine ⟨rival_lossless, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := h Bool Bool (fun s x => ∀ p, s = .inl p → x = p.1) (fun s x => ∀ p, s = .inl p → x = p.2.1)
    ⟨.ask true fun r => .ret (r.elim id fun _ => true), by rintro _ ⟨p, rfl⟩ _ h; cases h; rfl⟩
    ⟨.ask false fun r => .ret (r.elim id fun _ => true), by rintro _ ⟨p, rfl⟩ _ h; cases h; rfl⟩
  have key : ∀ τ : Strat Bool (Bool ⊕ Option Bool) (Bool × Bool), ∃ N, ∀ n ≥ N,
      rival.eval τ (.inr (true, n)) = rival.eval τ (.inr (false, n)) := by
    intro τ; induction τ with
    | ret a => exact ⟨0, fun _ _ => rfl⟩
    | ask t c ih =>
      obtain ⟨N, hN⟩ := ih (.inr none)
      refine ⟨N + 1, fun n hn => ?_⟩
      have h0 : n ≠ 0 := by omega
      simpa [Sys.eval, rival, h0] using hN (n - 1) (by omega)
  have val : ∀ x y n, rival.eval σ (.inl (x, y, n)) = (x, y) := fun x y n =>
    Prod.ext ((hσ _ ⟨(x, y, n), rfl⟩).1 _ rfl) ((hσ _ ⟨(x, y, n), rfl⟩).2 _ rfl)
  cases σ with
  | ret a => have h1 := val true true 0; have h2 := val false true 0; simp only [Sys.eval] at h1 h2; simp [h1] at h2
  | ask t c =>
    obtain ⟨N, hN⟩ := key (c (.inl true))
    have := hN N le_rfl
    cases t
    · have h1 := val true true N
      have h2 := val false true N
      simp only [Sys.eval, rival] at h1 h2 this
      simp_all
    · have h1 := val true true N
      have h2 := val true false N
      simp only [Sys.eval, rival] at h1 h2 this
      simp_all

/-- Two bits: `true` reads the first and flips it, `false` reads the second and erases both. -/
def flip : Sys (Bool × Bool) Bool Bool where
  rep t s := if t then s.1 else s.2
  nxt t s := if t then (!s.1, s.2) else (false, false)

/-- The undoability condition applies where neither `Local` nor `Lossless` holds. -/
theorem flip_separates : ¬ flip.Lossless ∧ ¬ Local (tracks (model flip)) ∧
    ∀ (B : Type) (Q' : Bool × Bool → B → Prop) (P : Set (Bool × Bool)), flip.Solvable Q' P →
      flip.Solvable (both (fun s x => x = s.1) Q') P := by
  have hl : ¬ flip.Lossless := fun h => by
    have := h false (true, true) (false, true) rfl (fun _ => rfl) [true]
    simp [flip] at this
  refine ⟨hl, fun h => hl (local_lossless h), fun B Q' P k => both_of_undoable ⟨.ask true .ret,
    ⟨undoable_of_injective ?_, fun _ => trivial⟩, fun s _ => rfl⟩ k⟩
  unfold flip; decide

/-! ## 7. For one given pair no test on boundedly many situations is exact -/

/-- Two questions, each settled by one test everywhere; settled together on every proper part of the live
situations; not on the whole.  For every size `n + 3`. -/
theorem pair_not_local (n : ℕ) :
    let M := oneShot (n + 1)
    let P : Set (Option (Fin (n + 1 + 2))) := Set.range some
    let Q (j : Fin (n + 1 + 2)) := fun s x => x = M.rep j s
    M.Solvable (Q 0) P ∧ M.Solvable (Q 1) P ∧ (∀ P' ⊂ P, M.Solvable (both (Q 0) (Q 1)) P') ∧
      ¬ M.Solvable (both (Q 0) (Q 1)) P := by
  intro M P Q
  refine ⟨⟨.ask 0 .ret, fun _ _ => rfl⟩, ⟨.ask 1 .ret, fun _ _ => rfl⟩, fun P' hP => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := (oneShot_not_local (n + 1)).1 P' hP
    refine ⟨σ.bind fun x => .ret (M.rep 0 (some x), M.rep 1 (some x)), fun s hs => ?_⟩
    rw [eval_bind]
    have h : s = some (M.eval σ s) := hσ s hs
    exact ⟨congrArg (M.rep 0) h.symm, congrArg (M.rep 1) h.symm⟩
  · rintro ⟨σ, hσ⟩
    refine (oneShot_not_local (n + 1)).2 ⟨σ.bind fun r => .ret
      (if r.1 = some 1 then (if r.2 = some 0 then 0 else 1) else r.1.getD 0), ?_⟩
    rintro _ ⟨x, rfl⟩
    have h := hσ (some x) ⟨x, rfl⟩
    have h1 : (M.eval σ (some x)).1 = some (if x = 0 then 0 + 1 else x) := h.1
    have h2 : (M.eval σ (some x)).2 = some (if x = 1 then 1 + 1 else x) := h.2
    rw [eval_bind]
    simp only [Sys.eval]
    change some x = some (if (M.eval σ (some x)).1 = some 1 then (if (M.eval σ (some x)).2 = some 0 then 0 else 1)
      else (M.eval σ (some x)).1.getD 0)
    rw [h1, h2]
    have e01 : (0 : Fin (n + 1 + 2)) ≠ 1 := by simp
    have e12 : (1 : Fin (n + 1 + 2)) + 1 ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_add, Fin.val_one, Fin.val_zero] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    by_cases h0 : x = 0
    · subst h0; simp
    · by_cases h1 : x = 1
      · subst h1; simp [e12]
      · simp [h0, h1]

end X1

#print axioms X1.pair_iff
#print axioms X1.pair_symm
#print axioms X1.pair_needs_kept
#print axioms X1.pair_everywhere_iff
#print axioms X1.local_tracks_iff
#print axioms X1.solvable_iff_cov
#print axioms X1.both_iff_keeping
#print axioms X1.solvable_iff_adaptive
#print axioms X1.both_iff_after
#print axioms X1.both_of_undoable
#print axioms X1.undoable_of_injective
#print axioms X1.lossless_of_undoable
#print axioms X1.local_freeConj
#print axioms X1.local_lossless
#print axioms X1.which_iff_master
#print axioms X1.conj_iff_freeConj
#print axioms X1.lossless_agree
#print axioms X1.swap_separates
#print axioms X1.kill_separates
#print axioms X1.bits_separates
#print axioms X1.rival_separates
#print axioms X1.flip_separates
#print axioms X1.pair_not_local
