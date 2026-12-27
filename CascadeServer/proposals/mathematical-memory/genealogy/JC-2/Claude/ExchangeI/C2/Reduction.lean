import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Closure
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lattice

/-!
# Reduction: what it is enough to settle

`R s U` says: to settle `s` it is enough to settle every member of `U`.  `Cov R G s` says that finitely deep use of
such reductions brings `s` into `G`.  Only Mathlib is imported.
-/

set_option autoImplicit false

namespace C2

universe u v
variable {S : Type u} {T : Type v}

abbrev Red (S : Type u) := S → Set S → Prop

inductive Cov (R : Red S) (G : Set S) : S → Prop
  | done {s} : s ∈ G → Cov R G s
  | step {s} (U : Set S) : R s U → (∀ u ∈ U, Cov R G u) → Cov R G s

variable {R : Red S} {G H : Set S} {s : S}

/-! ## Sequence and iteration -/

theorem Cov.trans (h : Cov R G s) (k : ∀ g ∈ G, Cov R H g) : Cov R H s := by
  induction h with
  | done h => exact k _ h
  | step U hU _ ih => exact .step U hU ih

theorem Cov.mono (hGH : G ⊆ H) (h : Cov R G s) : Cov R H s := h.trans fun _ hg => .done (hGH hg)

/-- Settling as a closure operator on sets of positions. -/
def cl (R : Red S) : ClosureOperator (Set S) :=
  ClosureOperator.mk' (fun G => {s | Cov R G s}) (fun _ _ h _ hs => Cov.mono h hs) (fun _ _ h => .done h)
    fun _ _ h => Cov.trans h fun _ h => h

theorem mem_cl : s ∈ cl R G ↔ Cov R G s := Iff.rfl

/-- Every closure operator is the settling of some reductions, so sequence and iteration are all that holds of
settling without a hypothesis on the reductions. -/
theorem exists_cl_eq (c : ClosureOperator (Set S)) : ∃ R : Red S, cl R = c := by
  refine ⟨fun s U => s ∈ c U, ClosureOperator.ext _ _ fun G => Set.ext fun s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · replace h := mem_cl.1 h
    induction h with
    | done h => exact c.le_closure G h
    | step U hU _ ih =>
      have := c.monotone (show U ≤ c G from ih)
      rw [c.idempotent] at this
      exact this hU
  · exact Cov.step G h fun _ hu => Cov.done hu

/-! ## Failure -/

/-- A trap: off the goal, and every reduction of a member leaves a member. -/
def Trap (R : Red S) (G D : Set S) : Prop := Disjoint D G ∧ ∀ t ∈ D, ∀ U, R t U → (U ∩ D).Nonempty

/-- This half uses no choice and no excluded middle. -/
theorem Trap.not_cov {D : Set S} (hD : ∀ t ∈ D, t ∉ G) (hR : ∀ t ∈ D, ∀ U, R t U → ∃ u ∈ U, u ∈ D)
    (h : Cov R G s) : s ∉ D := by
  induction h with
  | done h => exact fun hs => hD _ hs h
  | step U hU _ ih => exact fun hs => (hR _ hs U hU).elim fun u hu => ih u hu.1 hu.2

theorem isGreatest_trap (R : Red S) (G : Set S) : IsGreatest {D | Trap R G D} {s | ¬ Cov R G s} := by
  refine ⟨⟨Set.disjoint_left.2 fun s hs hG => hs (.done hG), fun s hs U hU => ?_⟩, fun D hD s hs h =>
    Trap.not_cov (fun _ ht => Set.disjoint_left.1 hD.1 ht) hD.2 h hs⟩
  by_contra hn
  exact hs (.step U hU fun u hu => by_contra fun h => hn ⟨u, hu, h⟩)

theorem not_cov_iff : ¬ Cov R G s ↔ ∃ D, s ∈ D ∧ Trap R G D :=
  ⟨fun h => ⟨_, h, (isGreatest_trap R G).1⟩, fun ⟨_, hs, hD⟩ => (isGreatest_trap R G).2 hD hs⟩

/-- Positions met on the way down from `s`. -/
inductive Below (R : Red S) (s : S) : S → Prop
  | refl : Below R s s
  | step {t u} (U : Set S) : Below R s t → R t U → u ∈ U → Below R s u

/-- If `s` can be settled into a set `F` but is not in `F`, some position below `s` is a last one outside `F`. -/
theorem Cov.exists_last (h : Cov R G s) (hs : s ∉ G) :
    ∃ t, Below R s t ∧ t ∉ G ∧ ∃ U, R t U ∧ U ⊆ G := by
  suffices H : ∀ t, Cov R G t → Below R s t → t ∉ G → ∃ t, Below R s t ∧ t ∉ G ∧ ∃ U, R t U ∧ U ⊆ G from
    H s h .refl hs
  intro t ht
  induction ht with
  | done h => exact fun _ hn => (hn h).elim
  | @step t U hU _ ih =>
    intro hb hn
    by_cases hg : U ⊆ G
    · exact ⟨t, hb, hn, U, hU, hg⟩
    · obtain ⟨u, hu, hug⟩ := Set.not_subset.1 hg
      exact ih u hu (hb.step U hU hu) hug

/-! ## Change of positions -/

theorem Cov.map {R' : Red T} {G' : Set T} (r : S → T → Prop) (hg : ∀ s t, r s t → s ∈ G → t ∈ G')
    (hr : ∀ s t, r s t → ∀ U, R s U → ∃ V, R' t V ∧ ∀ v ∈ V, ∃ u ∈ U, r u v) (h : Cov R G s) :
    ∀ {t}, r s t → Cov R' G' t := by
  induction h with
  | done h => exact fun hst => .done (hg _ _ hst h)
  | step U hU _ ih =>
    intro t hst
    obtain ⟨V, hV, hVU⟩ := hr _ _ hst U hU
    exact .step V hV fun v hv => (hVU v hv).elim fun u hu => ih u hu.1 hu.2

theorem cov_preimage_iff {R' : Red T} {G' : Set T} (d : S → T)
    (forth : ∀ s U, R s U → ∃ V, R' (d s) V ∧ V ⊆ d '' U) (back : ∀ s V, R' (d s) V → ∃ U, R s U ∧ d '' U ⊆ V) :
    Cov R (d ⁻¹' G') s ↔ Cov R' G' (d s) := by
  refine ⟨fun h => h.map (fun s t => d s = t) (by rintro s _ rfl h; exact h) ?_ rfl, fun h =>
    h.map (fun t s => d s = t) (by rintro _ s rfl h; exact h) ?_ rfl⟩
  · rintro s _ rfl U hU
    obtain ⟨V, hV, h⟩ := forth s U hU
    exact ⟨V, hV, fun v hv => h hv⟩
  · rintro _ s rfl V hV
    obtain ⟨U, hU, h⟩ := back s V hV
    exact ⟨U, hU, fun u hu => ⟨_, h ⟨u, hu, rfl⟩, rfl⟩⟩

/-! ## Finite reasons, and withdrawal of goals -/

/-- Each reduction can be replaced by a finite part of it. -/
def Finitary (R : Red S) : Prop := ∀ s U, R s U → ∃ V ⊆ U, V.Finite ∧ R s V

theorem Cov.finite (hR : Finitary R) (h : Cov R G s) : ∃ F ⊆ G, F.Finite ∧ Cov R F s := by
  induction h with
  | done h => exact ⟨{_}, Set.singleton_subset_iff.2 h, Set.finite_singleton _, .done rfl⟩
  | @step s U hU _ ih =>
    obtain ⟨V, hVU, hV, hR'⟩ := hR s U hU
    choose! F h1 h2 h3 using ih
    exact ⟨⋃ u ∈ V, F u, Set.iUnion₂_subset fun u hu => h1 u (hVU hu), hV.biUnion fun u hu => h2 u (hVU hu),
      .step V hR' fun u hu => (h3 u (hVU hu)).mono (Set.subset_biUnion_of_mem (u := F) hu)⟩

/-- With finite reasons, what stays settled after goals are withdrawn is read off the minimal sets of goals. -/
theorem cov_diff_iff_minimal (hR : Finitary R) (W : Set S) :
    Cov R (G \ W) s ↔ ∃ L ⊆ G, Minimal (fun L => Cov R L s) L ∧ Disjoint L W := by
  constructor
  · intro h
    obtain ⟨F, hF, hf, hc⟩ := h.finite hR
    obtain ⟨L, ⟨hLF, hL⟩, hmin⟩ := Set.Finite.exists_minimal
      (s := {L | L ⊆ F ∧ Cov R L s}) (hf.finite_subsets.subset fun L (h : L ⊆ F ∧ _) => h.1) ⟨F, subset_rfl, hc⟩
    replace hL : Minimal (fun L => Cov R L s) L := ⟨hL, fun K hK hKL => hmin ⟨hKL.trans hLF, hK⟩ hKL⟩
    exact ⟨L, (hLF.trans hF).trans Set.sdiff_subset, hL, Set.disjoint_left.2 fun x hx => (hF (hLF hx)).2⟩
  · exact fun ⟨L, hL, hm, hd⟩ => hm.prop.mono (Set.subset_sdiff.2 ⟨hL, hd⟩)

/-! ## Alternatives -/

/-- A choice between goals can be made in advance iff each reduction already follows from one of its members. -/
theorem alternatives_iff (R : Red S) :
    (∀ G s, Cov R G s → ∃ g ∈ G, Cov R {g} s) ↔ ∀ s U, R s U → ∃ u ∈ U, Cov R {u} s := by
  refine ⟨fun h s U hU => h U s (.step U hU fun _ => .done), fun h G s hs => ?_⟩
  induction hs with
  | done h => exact ⟨_, h, .done rfl⟩
  | @step s U hU _ ih =>
    obtain ⟨u, hu, hs⟩ := h s U hU
    obtain ⟨g, hg, hu⟩ := ih u hu
    exact ⟨g, hg, hs.trans (by rintro _ rfl; exact hu)⟩

/-! ## Conjunction -/

section Conjunction
variable [Preorder S]

/-- The reductions `R` together with: a position is settled when one above it is. -/
def withDown (R : Red S) : Red S := fun s U => R s U ∨ ∃ t, s ≤ t ∧ U = {t}

theorem Cov.down {t : S} (hst : s ≤ t) (h : Cov (withDown R) G t) : Cov (withDown R) G s :=
  .step {t} (.inr ⟨t, hst, rfl⟩) (by rintro _ rfl; exact h)

/-- A reduction of `s` can be carried out at every `t` below `s` without leaving what lies below `t`. -/
def Local (R : Red S) : Prop :=
  ∀ s U, R s U → ∀ t ≤ s, Cov (withDown R) {v | v ≤ t ∧ ∃ u ∈ U, v ≤ u} t

/-- **Conjunction.**  Two goals that can each be settled can always be settled together iff the reductions are local. -/
theorem conjunction_iff (R : Red S) :
    (∀ G H : Set S, IsLowerSet G → IsLowerSet H → ∀ s, Cov (withDown R) G s → Cov (withDown R) H s →
      Cov (withDown R) (G ∩ H) s) ↔ Local R := by
  constructor
  · intro h s U hU t hts
    refine (h {v | v ≤ t} {v | ∃ u ∈ U, v ≤ u} (fun _ _ h k => h.trans k)
      (fun _ _ h ⟨u, hu, k⟩ => ⟨u, hu, h.trans k⟩) t (.done le_rfl) ?_)
    exact Cov.down hts (.step U (.inl hU) fun u hu => .done ⟨u, hu, le_rfl⟩)
  · intro hl G H hG hH
    have inG : ∀ t, Cov (withDown R) H t → ∀ v ≤ t, v ∈ G → Cov (withDown R) (G ∩ H) v := by
      intro t h
      induction h with
      | done h => exact fun v hv hg => .done ⟨hg, hH hv h⟩
      | step U hU _ ih =>
        rcases hU with hU | ⟨w, hw, rfl⟩
        · exact fun v hv hg => (hl _ U hU v hv).trans fun x ⟨hx, u, hu, hxu⟩ => ih u hu x hxu (hG hx hg)
        · exact fun v hv hg => ih w rfl v (hv.trans hw) hg
    suffices ∀ s, Cov (withDown R) G s → ∀ v ≤ s, Cov (withDown R) H v → Cov (withDown R) (G ∩ H) v from
      fun s h => this s h s le_rfl
    intro s h
    induction h with
    | done h => exact fun v hv k => inG v k v le_rfl (hG hv h)
    | step U hU _ ih =>
      rcases hU with hU | ⟨w, hw, rfl⟩
      · exact fun v hv k => (hl _ U hU v hv).trans fun x ⟨hx, u, hu, hxu⟩ => ih u hu x hxu (k.down hx)
      · exact fun v hv k => ih w rfl v (hv.trans hw) k

/-- Reductions of a position restrict to the positions below it. -/
def Persistent (R : Red S) : Prop := ∀ s U, R s U → ∀ t ≤ s, ∃ V, R t V ∧ ∀ v ∈ V, ∃ u ∈ U, v ≤ u

/-- Reductions lead to positions below the one reduced. -/
def Refining (R : Red S) : Prop := ∀ s U, R s U → ∀ u ∈ U, u ≤ s

/-- For persistent reductions and lower goals the added reductions change nothing. -/
theorem cov_withDown_iff (hR : Persistent R) (hG : IsLowerSet G) : Cov (withDown R) G s ↔ Cov R G s := by
  refine ⟨fun h => ?_, fun h => h.map (· = ·) (by rintro s _ rfl h; exact h)
    (by rintro s _ rfl U hU; exact ⟨U, .inl hU, fun u hu => ⟨u, hu, rfl⟩⟩) rfl⟩
  suffices ∀ v ≤ s, Cov R G v from this s le_rfl
  induction h with
  | done h => exact fun v hv => .done (hG hv h)
  | step U hU _ ih =>
    rcases hU with hU | ⟨w, hw, rfl⟩
    · intro v hv
      obtain ⟨V, hV, h⟩ := hR _ U hU v hv
      exact .step V hV fun x hx => (h x hx).elim fun u hu => ih u hu.1 x hu.2
    · exact fun v hv => ih w rfl v (hv.trans hw)

theorem local_of_persistent (hR : Persistent R) (hR' : Refining R) : Local R := fun s U hU t ht =>
  let ⟨V, hV, h⟩ := hR s U hU t ht
  .step V (.inl hV) fun v hv => .done ⟨hR' t V hV v hv, h v hv⟩

/-- The usable form: persistent and refining reductions settle two lower goals together. -/
theorem Cov.inter (hR : Persistent R) (hR' : Refining R) (hG : IsLowerSet G) (hH : IsLowerSet H)
    (h : Cov R G s) (k : Cov R H s) : Cov R (G ∩ H) s :=
  (cov_withDown_iff hR (hG.inter hH)).1 ((conjunction_iff R).2 (local_of_persistent hR hR') G H hG hH s
    ((cov_withDown_iff hR hG).2 h) ((cov_withDown_iff hR hH).2 k))

end Conjunction

/-- Without an order: any two ways of settling a position meet iff no reduction does anything, that is, each has its
own position among its members or its position is settled outright. -/
theorem meet_iff_trivial (R : Red S) : (∀ G H s, Cov R G s → Cov R H s → Cov R (G ∩ H) s) ↔
    ∀ s U, R s U → s ∈ U ∨ Cov R ∅ s := by
  constructor
  · intro h s U hU
    by_cases hs : s ∈ U
    · exact .inl hs
    · have := h {s} U s (.done rfl) (.step U hU fun _ => .done)
      rw [Set.singleton_inter_eq_empty.2 hs] at this
      exact .inr this
  · intro h G H s hs hk
    induction hs with
    | @done s hs =>
      induction hk with
      | done hk => exact .done ⟨hs, hk⟩
      | step U hU _ ih => exact (h _ U hU).elim (fun hm => ih _ hm hs) (Cov.mono (Set.empty_subset _))
    | step U hU _ ih => exact (h _ U hU).elim (fun hm => ih _ hm hk) (Cov.mono (Set.empty_subset _))

/-! ## What settling forgets: the number of steps -/

/-- Settled within `n` steps. -/
def Within (R : Red S) (G : Set S) : ℕ → S → Prop
  | 0, s => s ∈ G
  | n + 1, s => s ∈ G ∨ ∃ U, R s U ∧ ∀ u ∈ U, Within R G n u

theorem Within.mono {n : ℕ} : ∀ {m s}, n ≤ m → Within R G n s → Within R G m s := by
  induction n with
  | zero => intro m s _ h; cases m with
    | zero => exact h
    | succ m => exact .inl h
  | succ n ih =>
    intro m s hm h
    obtain _ | m := m
    · omega
    · exact h.imp id fun ⟨U, hU, h⟩ => ⟨U, hU, fun u hu => ih (by omega) (h u hu)⟩

theorem Within.cov {n : ℕ} : ∀ {s}, Within R G n s → Cov R G s := by
  induction n with
  | zero => exact fun h => .done h
  | succ n ih => rintro s (h | ⟨U, hU, h⟩); exacts [.done h, .step U hU fun u hu => ih (h u hu)]

theorem exists_within_iff (hR : Finitary R) : (∃ n, Within R G n s) ↔ Cov R G s := by
  refine ⟨fun ⟨n, h⟩ => h.cov, fun h => ?_⟩
  induction h with
  | done h => exact ⟨0, h⟩
  | @step s U hU _ ih =>
    obtain ⟨V, hVU, hV, hs⟩ := hR s U hU
    choose! n hn using ih
    obtain ⟨m, hm⟩ := (hV.image n).bddAbove
    exact ⟨m + 1, .inr ⟨V, hs, fun u hu => (hn u (hVU hu)).mono (hm ⟨u, hu, rfl⟩)⟩⟩

/-- **A limit.**  Two systems settle exactly the same positions into every goal, and need `n` steps and one. -/
theorem steps_not_determined :
    let R₁ : Red ℕ := fun s U => 0 < s ∧ U = {s - 1}
    let R₂ : Red ℕ := fun s U => ∃ k ≤ s, U = {k}
    cl R₁ = cl R₂ ∧ (∀ n m, Within R₁ {0} m n ↔ n ≤ m) ∧ ∀ n, Within R₂ {0} 1 n := by
  intro R₁ R₂
  have h1 (G : Set ℕ) (k n : ℕ) (hk : Cov R₁ G k) : Cov R₁ G (k + n) := by
    induction n with
    | zero => exact hk
    | succ n ih => exact .step {k + n} ⟨by omega, by simp [← add_assoc]⟩ (by rintro _ rfl; exact ih)
  refine ⟨ClosureOperator.ext _ _ fun G => Set.ext fun s => ⟨fun h => ?_, fun h => ?_⟩, ?_, fun n =>
    .inr ⟨{0}, ⟨0, n.zero_le, rfl⟩, fun _ h => h⟩⟩
  · replace h := mem_cl.1 h
    induction h with
    | done h => exact Cov.done h
    | step U hU _ ih => exact Cov.step U ⟨_, Nat.sub_le _ 1, hU.2⟩ ih
  · replace h := mem_cl.1 h
    induction h with
    | done h => exact Cov.done h
    | step U hU _ ih =>
      obtain ⟨k, hk, rfl⟩ := hU
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact h1 G k n (ih k rfl)
  · intro n m
    induction m generalizing n with
    | zero => simp [Within]
    | succ m ih =>
      constructor
      · rintro (h | ⟨_, ⟨h, rfl⟩, k⟩)
        · obtain rfl : n = 0 := h
          omega
        · have := (ih _).1 (k _ rfl)
          omega
      · intro h
        rcases n.eq_zero_or_pos with rfl | hn
        · exact .inl rfl
        · exact .inr ⟨_, ⟨hn, rfl⟩, by rintro _ rfl; exact (ih _).2 (by omega)⟩

end C2

#print axioms C2.Cov.trans
#print axioms C2.Trap.not_cov
#print axioms C2.Cov.map
#print axioms C2.exists_cl_eq
#print axioms C2.isGreatest_trap
#print axioms C2.Cov.exists_last
#print axioms C2.cov_diff_iff_minimal
#print axioms C2.alternatives_iff
#print axioms C2.conjunction_iff
#print axioms C2.Cov.inter
#print axioms C2.meet_iff_trivial
#print axioms C2.exists_within_iff
#print axioms C2.steps_not_determined
