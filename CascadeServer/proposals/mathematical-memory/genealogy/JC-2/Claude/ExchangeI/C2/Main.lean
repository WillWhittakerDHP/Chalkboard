import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Closure
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lattice
import CascadeMemory.Inquiry.Revision.Justification
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Settling.Strategies.Settleability
import CascadeMemory.ChoiceSystem.Predecessor.NestedKernel
import CascadeMemory.Withdrawal.FiniteReasons
import CascadeMemory.Inquiry.DisturbingTests.HarmlessTests

set_option autoImplicit false

/-!
# Reduction: what it is enough to settle

`R s U` says: to settle `s` it is enough to settle every member of `U`.  `Cov R G s` says that finitely deep use of
such reductions brings `s` into `G`.  Only Mathlib is imported.
-/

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

/-!
# Reduction and the inquiry modules
Definitions, and the unfolding lemmas `ask_iff`, `preset_cons_iff`, are taken from the corpus; none of the theorems
recovered here is used.
-/

namespace C2

/-! ## 1. Justifications (`Inquiry.Revision.Justification`) -/

section Justification
open Cascade.Inquiry.Revision.Justification
variable {M Tok : Type}

theorem derives_iff_cov (just : Tok → Set (Set Tok)) (E : Set Tok) (t : Tok) :
    Derives just E t ↔ Cov (fun t A => A ∈ just t) E t := by
  constructor <;> intro h <;> induction h with
  | _ => first | exact .done ‹_› | exact .asserted ‹_› | exact .step _ ‹_› ‹_› | exact .derived ‹_› ‹_›

/-- Recovers `Justification.isGreatest_not_derives`. -/
theorem isGreatest_not_derives' (just : Tok → Set (Set Tok)) (E : Set Tok) :
    IsGreatest {D : Set Tok | Disjoint D E ∧ ∀ t ∈ D, ∀ A ∈ just t, (A ∩ D).Nonempty} {t | ¬ Derives just E t} := by
  simp only [derives_iff_cov]
  exact isGreatest_trap _ E

/-- `Justification.in_diff_iff_minimal_environment` for every environment, when justifications have finitely many
antecedents; that theorem asks instead for a finite environment. -/
theorem in_diff_iff_minimal (J : JInquiry M Tok) (hJ : ∀ t, ∀ A ∈ J.just t, A.Finite) (E W : Set Tok) (t : Tok) :
    In J (E \ W) t ↔ ∃ L ⊆ E, Minimal (fun L => In J L t) L ∧ Disjoint L W := by
  simp only [In, derives_iff_cov]
  exact cov_diff_iff_minimal (fun s U hU => ⟨U, subset_rfl, hJ s U hU, hU⟩) W

/-- Alternative support is failure of conjunction: every node has one least environment, in the sense that any two
environments that derive it have a common part that does, iff no justification does any work. -/
theorem environments_meet_iff (just : Tok → Set (Set Tok)) :
    (∀ E E' t, Derives just E t → Derives just E' t → Derives just (E ∩ E') t) ↔
      ∀ t, ∀ A ∈ just t, t ∈ A ∨ Derives just ∅ t := by
  simp only [derives_iff_cov]
  exact meet_iff_trivial _

end Justification

/-! ## 2. Plans on a subject that tests change (`Inquiry.DisturbingTests.AdaptivePlans`) -/

section Plans
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
variable {X E Y : Type*} (M : Model X E Y)

/-- Positions are relations between current states; a test reduces one to its branches. -/
def branches : Red (Pairs X) := fun D U => ∃ e, U = Set.range (M.branch D e)
def pools : Red (Pairs X) := fun D U => ∃ e, U = {M.pooled D e}
def empty : Set (Pairs X) := {D | ¬ occupied D}

theorem separates_nil {D : Pairs X} {u : Unit} : separates D (M.run (.done u)) ↔ D ∈ empty :=
  ⟨fun h ⟨x, x', hd⟩ => h x x' hd rfl, fun h x x' hd => (h ⟨x, x', hd⟩).elim⟩

theorem adaptive_iff_cov (D : Pairs X) : M.adaptive D ↔ Cov (branches M) empty D := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing D with
    | done => exact .done ((separates_nil M).1 ht)
    | ask e k ih =>
      refine .step _ ⟨e, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      exact ih y _ ((M.ask_iff _ _ _).1 ht y)
  · intro h
    induction h with
    | done h => exact ⟨.done (), (separates_nil M).2 h⟩
    | step U hU _ ih =>
      obtain ⟨e, rfl⟩ := hU
      choose k hk using fun y => ih _ ⟨y, rfl⟩
      exact ⟨.ask e k, (M.ask_iff _ _ _).2 hk⟩

theorem fixed_iff_cov (D : Pairs X) : M.fixed D ↔ Cov (pools M) empty D := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing D with
    | nil => exact .done ((separates_nil M).1 hw)
    | cons e w ih => exact .step _ ⟨e, rfl⟩ (by rintro _ rfl; exact ih _ ((M.preset_cons_iff _ _ _).1 hw))
  · intro h
    induction h with
    | done h => exact ⟨[], (separates_nil M).2 h⟩
    | step U hU _ ih =>
      obtain ⟨e, rfl⟩ := hU
      obtain ⟨w, hw⟩ := ih _ rfl
      exact ⟨e :: w, (M.preset_cons_iff _ _ _).2 hw⟩

theorem trap_branches_iff (L : Pairs X → Prop) : Trap (branches M) empty {D | L D} ↔ M.adaptiveTrap L := by
  constructor
  · rintro ⟨h0, h⟩ D hD
    refine ⟨by_contra fun hn => Set.disjoint_left.1 h0 hD hn, fun e => ?_⟩
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := h D hD _ ⟨e, rfl⟩
    exact ⟨y, h⟩
  · refine fun h => ⟨Set.disjoint_left.2 fun D hD hn => hn (h D hD).1, ?_⟩
    rintro D hD _ ⟨e, rfl⟩
    exact ((h D hD).2 e).elim fun y hy => ⟨_, ⟨y, rfl⟩, hy⟩

theorem trap_pools_iff (L : Pairs X → Prop) : Trap (pools M) empty {D | L D} ↔ M.fixedTrap L := by
  constructor
  · rintro ⟨h0, h⟩ D hD
    refine ⟨by_contra fun hn => Set.disjoint_left.1 h0 hD hn, fun e => ?_⟩
    obtain ⟨_, rfl, h⟩ := h D hD _ ⟨e, rfl⟩
    exact h
  · refine fun h => ⟨Set.disjoint_left.2 fun D hD hn => hn (h D hD).1, ?_⟩
    rintro D hD _ ⟨e, rfl⟩
    exact ⟨_, rfl, (h D hD).2 e⟩

/-- Recovers `Model.no_adaptive_iff`. -/
theorem no_adaptive_iff' (D : Pairs X) : ¬ M.adaptive D ↔ ∃ L, M.adaptiveTrap L ∧ L D := by
  rw [adaptive_iff_cov, not_cov_iff]
  exact ⟨fun ⟨L, hD, hL⟩ => ⟨fun C => C ∈ L, (trap_branches_iff M _).1 hL, hD⟩,
    fun ⟨L, hL, hD⟩ => ⟨{C | L C}, hD, (trap_branches_iff M L).2 hL⟩⟩

/-- Recovers `Model.no_fixed_iff`. -/
theorem no_fixed_iff' (D : Pairs X) : ¬ M.fixed D ↔ ∃ L, M.fixedTrap L ∧ L D := by
  rw [fixed_iff_cov, not_cov_iff]
  exact ⟨fun ⟨L, hD, hL⟩ => ⟨fun C => C ∈ L, (trap_pools_iff M _).1 hL, hD⟩,
    fun ⟨L, hL, hD⟩ => ⟨{C | L C}, hD, (trap_pools_iff M L).2 hL⟩⟩

/-- A list settles one of two goals as soon as it settles their union, whatever the goals: with pooled branches
alternatives can be decided in advance (they cannot for `branches`). -/
theorem pools_alternatives (G : Set (Pairs X)) (D : Pairs X) (h : Cov (pools M) G D) : ∃ C ∈ G, Cov (pools M) {C} D :=
  (alternatives_iff _).2 (by rintro s _ ⟨e, rfl⟩; exact ⟨_, rfl, .step _ ⟨e, rfl⟩ fun _ => .done⟩) G D h

/-- Recovers `Model.last_choice`: it is the last position outside the positions that a list settles. -/
theorem last_choice' {D : Pairs X} (ha : M.adaptive D) (hf : ¬ M.fixed D) : ∃ C, M.Reached D C ∧ M.fork C := by
  obtain ⟨C, hb, hC, _, ⟨e, rfl⟩, hU⟩ := Cov.exists_last (G := {C | M.fixed C})
    (((adaptive_iff_cov M D).1 ha).mono fun C hC => (fixed_iff_cov M C).2 (.done hC)) hf
  refine ⟨C, ?_, hC, e, fun y => hU ⟨y, rfl⟩⟩
  clear hC hU
  induction hb with
  | refl => exact .start
  | step U _ hU hu ih => obtain ⟨e, rfl⟩ := hU; obtain ⟨y, rfl⟩ := hu; exact .step ih e y

end Plans

/-! ## 3. Settling a family by tests that leave it alone (`Settling`) -/

section Settling
open Cascade.Settling _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
variable {X Y Z ι O : Type} {t : ι → X → O} {A : Set ι} {Γ : Set X}

def cells (t : ι → X → O) (A : Set ι) : Red (Set X) := fun Γ U => ∃ i ∈ A, U = Set.range (cell t Γ i)

theorem settled_iff_cov (R : X → Y → Prop) :
    (∃ σ : Tree ι O Y, σ.UsesOnly A ∧ settles R t σ Γ) ↔ Cov (cells t A) (mentionSome R) Γ := by
  constructor
  · rintro ⟨σ, hA, hs⟩
    induction σ generalizing Γ with
    | done y => exact .done ⟨y, hs⟩
    | ask i k ih =>
      refine .step _ ⟨i, hA.1, rfl⟩ ?_
      rintro _ ⟨o, rfl⟩
      exact ih o (hA.2 o) (hs o)
  · intro h
    induction h with
    | done h => exact h.elim fun y hy => ⟨.done y, trivial, hy⟩
    | step U hU _ ih =>
      obtain ⟨i, hi, rfl⟩ := hU
      choose k hk using fun o => ih _ ⟨o, rfl⟩
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem cells_persistent : Persistent (cells t A) := by
  rintro Γ _ ⟨i, hi, rfl⟩ Δ hΔ
  refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
  rintro _ ⟨o, rfl⟩
  exact ⟨_, ⟨o, rfl⟩, fun x hx => ⟨hΔ hx.1, hx.2⟩⟩

theorem cells_refining : Refining (cells t A) := by
  rintro Γ _ ⟨i, _, rfl⟩ _ ⟨o, rfl⟩
  exact fun x hx => hx.1

theorem mentionSome_lower (R : X → Y → Prop) : IsLowerSet (mentionSome R) :=
  fun _ _ h ⟨y, hy⟩ => ⟨y, fun x hx => hy x (h hx)⟩

/-- **Two questions together.**  With tests that leave the case alone, two questions that can each be settled can be
settled together, whatever the tests, their number and their outcomes. -/
theorem settled_pair (R : X → Y → Prop) (Q : X → Z → Prop)
    (h : ∃ σ : Tree ι O Y, σ.UsesOnly A ∧ settles R t σ Γ) (k : ∃ σ : Tree ι O Z, σ.UsesOnly A ∧ settles Q t σ Γ) :
    ∃ σ : Tree ι O (Y × Z), σ.UsesOnly A ∧ settles (fun x p => R x p.1 ∧ Q x p.2) t σ Γ := by
  rw [settled_iff_cov] at *
  refine (Cov.inter cells_persistent cells_refining (mentionSome_lower R) (mentionSome_lower Q) h k).mono ?_
  rintro Δ (h : Δ ∈ mentionSome R ∧ Δ ∈ mentionSome Q)
  exact h.1.elim fun y hy => h.2.elim fun z hz => ⟨(y, z), fun x hx => ⟨hy x hx, hz x hx⟩⟩

/-- A family that no accessible test splits and that has no common response traps every strategy, of any depth. -/
theorem not_settled_of_unsplit (R : X → Y → Prop) {Δ : Set X} (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty)
    (hs : ∀ i ∈ A, ∀ x ∈ Δ, ∀ x' ∈ Δ, t i x = t i x') (hR : Δ ∉ mentionSome R) :
    ¬ ∃ σ : Tree ι O Y, σ.UsesOnly A ∧ settles R t σ Γ := by
  rw [settled_iff_cov, not_cov_iff]
  refine ⟨{Γ | Δ ⊆ Γ}, hΔ, Set.disjoint_left.2 fun Γ h hG => hR (mentionSome_lower R h hG), ?_⟩
  rintro Γ h _ ⟨i, hi, rfl⟩
  obtain ⟨d, hd⟩ := hne
  exact ⟨_, ⟨t i d, rfl⟩, fun x hx => ⟨h hx, hs i hi x hx d hd⟩⟩

end Settling

/-! ### Strategies whose success obeys one clause for asking (`Inquiry.DisturbingTests.StrategyTraps`) -/

section Clause
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
variable {S ι O A : Type*} {wins : Tree ι O A → S → Prop} {ok : S → ι → Prop} {next : S → ι → O → S}

theorem wins_iff_cov (ha : ∀ i k s, wins (.ask i k) s ↔ ok s i ∧ ∀ o, wins (k o) (next s i o)) {s : S} :
    (∃ t, wins t s) ↔
      Cov (fun s U => ∃ i, ok s i ∧ U = Set.range (next s i)) {s | ∃ a, wins (.done a) s} s := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing s with
    | done a => exact .done ⟨a, ht⟩
    | ask i k ih =>
      obtain ⟨hi, h⟩ := (ha i k s).1 ht
      exact .step _ ⟨i, hi, rfl⟩ (by rintro _ ⟨o, rfl⟩; exact ih o (h o))
  · intro h
    induction h with
    | done h => exact h.elim fun a h => ⟨_, h⟩
    | step U hU _ ih =>
      obtain ⟨i, hi, rfl⟩ := hU
      choose k hk using fun o => ih _ ⟨o, rfl⟩
      exact ⟨.ask i k, (ha i k _).2 ⟨hi, hk⟩⟩

/-- Recovers `StrategyTraps.forall_not_wins_iff`. -/
theorem forall_not_wins_iff' (ha : ∀ i k s, wins (.ask i k) s ↔ ok s i ∧ ∀ o, wins (k o) (next s i o)) {s : S} :
    (∀ t, ¬ wins t s) ↔
      ∃ C : Set S, s ∈ C ∧ ∀ s ∈ C, (∀ a, ¬ wins (.done a) s) ∧ ∀ i, ok s i → ∃ o, next s i o ∈ C := by
  rw [← not_exists, wins_iff_cov ha, not_cov_iff]
  refine exists_congr fun C => and_congr_right fun _ => ⟨fun ⟨h0, h⟩ s hs => ⟨fun a hw => ?_, fun i hi => ?_⟩,
    fun h => ⟨Set.disjoint_left.2 fun s hs ⟨a, hw⟩ => (h s hs).1 a hw, ?_⟩⟩
  · exact Set.disjoint_left.1 h0 hs ⟨a, hw⟩
  · obtain ⟨_, ⟨o, rfl⟩, ho⟩ := h s hs _ ⟨i, hi, rfl⟩
    exact ⟨o, ho⟩
  · rintro s hs _ ⟨i, hi, rfl⟩
    exact ((h s hs).2 i hi).elim fun o ho => ⟨_, ⟨o, rfl⟩, ho⟩

end Clause

/-! ## 4. The boundary of conjunction: tests that use up what they read -/

section Destructive
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

/-- Two bits.  Either can be read, and reading erases both. -/
def oneShot : Model (Bool × Bool) Bool Bool := ⟨fun e x => if e then x.1 else x.2, fun _ _ => (false, false)⟩

/-- Each bit can be found, and the two together cannot, by any strategy. -/
theorem oneShot_no_pair : oneShot.adaptive (disagreements (fun _ => True) Prod.fst) ∧
    oneShot.adaptive (disagreements (fun _ => True) Prod.snd) ∧
      ¬ oneShot.adaptive (disagreements (fun _ => True) id) := by
  refine ⟨⟨.ask true fun _ => .done (), fun x x' h hr => h.2.2 (by simpa [Model.run, oneShot] using hr)⟩,
    ⟨.ask false fun _ => .done (), fun x x' h hr => h.2.2 (by simpa [Model.run, oneShot] using hr)⟩, ?_⟩
  rw [no_adaptive_iff']
  refine ⟨fun D => D = disagreements (fun _ => True) id ∨ D (false, false) (false, false), ?_, .inl rfl⟩
  rintro D (rfl | h)
  · refine ⟨⟨(true, true), (false, false), trivial, trivial, by decide⟩, fun e => ⟨false, .inr ?_⟩⟩
    cases e
    · exact ⟨(true, false), (false, false), ⟨trivial, trivial, by decide⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨(false, true), (false, false), ⟨trivial, trivial, by decide⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨_, _, h⟩, fun e => ⟨false, .inr ⟨_, _, h, by cases e <;> rfl, by cases e <;> rfl, rfl, rfl⟩⟩⟩

/-- Positions that remember the original state: pairs of an original and a present state. -/
def track {X E Y : Type*} (M : Model X E Y) (P : Set (X × X)) (e : E) (y : Y) : Set (X × X) :=
  {p | ∃ u, (p.1, u) ∈ P ∧ M.read e u = y ∧ M.effect e u = p.2}

def tracks {X E Y : Type*} (M : Model X E Y) : Red (Set (X × X)) := fun P U => ∃ e, U = Set.range (track M P e)

def answered {X Z : Type*} (q : X → Z) : Set (Set (X × X)) := {P | ∀ p ∈ P, ∀ p' ∈ P, q p.1 = q p'.1}

def start {X : Type*} (F : X → Prop) : Set (X × X) := {p | F p.1 ∧ p.2 = p.1}

variable {X E Y Z Z' : Type*} {M : Model X E Y} {F : X → Prop}

/-- Plans for a question about the original state, as settling of positions that remember it. -/
theorem adaptive_iff_tracks (q : X → Z) :
    M.adaptive (disagreements F q) ↔ Cov (tracks M) (answered q) (start F) := by
  let d (P : Set (X × X)) : Pairs X := fun u v => ∃ o o', (o, u) ∈ P ∧ (o', v) ∈ P ∧ q o ≠ q o'
  have hs : d (start F) = disagreements F q := by
    funext u v
    refine propext ⟨?_, fun ⟨h, h', hq⟩ => ⟨u, v, ⟨h, rfl⟩, ⟨h', rfl⟩, hq⟩⟩
    rintro ⟨o, o', ⟨h, hu⟩, ⟨h', hv⟩, hq⟩
    obtain rfl : u = o := hu
    obtain rfl : v = o' := hv
    exact ⟨h, h', hq⟩
  have hb (P : Set (X × X)) (e : E) (y : Y) : M.branch (d P) e y = d (track M P e y) := by
    funext u v
    refine propext ⟨?_, ?_⟩
    · rintro ⟨x, x', ⟨o, o', h, h', hq⟩, h1, h2, h3, h4⟩
      exact ⟨o, o', ⟨x, h, h1, h3⟩, ⟨x', h', h2, h4⟩, hq⟩
    · rintro ⟨o, o', ⟨x, h, h1, h3⟩, ⟨x', h', h2, h4⟩, hq⟩
      exact ⟨x, x', ⟨o, o', h, h', hq⟩, h1, h2, h3, h4⟩
  have hg : d ⁻¹' empty = answered q := by
    ext P
    constructor
    · exact fun h p hp p' hp' => by_contra fun hq => h ⟨p.2, p'.2, p.1, p'.1, hp, hp', hq⟩
    · rintro h ⟨u, v, o, o', hu, hv, hq⟩
      exact hq (h _ hu _ hv)
  rw [adaptive_iff_cov, ← hs, ← hg]
  refine (cov_preimage_iff d ?_ ?_).symm
  · rintro P _ ⟨e, rfl⟩
    refine ⟨_, ⟨e, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, (hb P e y).symm⟩
  · rintro P _ ⟨e, rfl⟩
    refine ⟨_, ⟨e, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, hb P e y⟩

theorem tracks_persistent : Persistent (tracks M) := by
  rintro P _ ⟨e, rfl⟩ P' hP
  refine ⟨_, ⟨e, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨_, ⟨y, rfl⟩, fun p ⟨u, hu, h⟩ => ⟨u, hP hu, h⟩⟩

theorem answered_lower (q : X → Z) : IsLowerSet (answered q) := fun _ _ h k p hp p' hp' => k p (h hp) p' (h hp')

/-- Where the tests are local, two questions about the original state are settled together if each is settled. -/
theorem adaptive_pair (hM : Local (tracks M)) {q : X → Z} {q' : X → Z'} (h : M.adaptive (disagreements F q))
    (k : M.adaptive (disagreements F q')) : M.adaptive (disagreements F fun x => (q x, q' x)) := by
  rw [adaptive_iff_tracks] at *
  rw [← cov_withDown_iff tracks_persistent (answered_lower _)] at *
  refine ((conjunction_iff _).2 hM _ _ (answered_lower q) (answered_lower q') _ h k).mono ?_
  rintro P (⟨h, k⟩ : P ∈ answered q ∧ P ∈ answered q') p hp p' hp'
  exact Prod.ext (h p hp p' hp') (k p hp p' hp')

theorem tracks_local_of_no_effect (h : ∀ e x, M.effect e x = x) : Local (tracks M) := by
  refine local_of_persistent tracks_persistent ?_
  rintro P _ ⟨e, rfl⟩ _ ⟨y, rfl⟩ p ⟨u, hu, _, hp⟩
  rw [h] at hp
  rwa [hp] at hu

/-- Reading that uses up its subject is not local, by the failure above. -/
theorem oneShot_not_local : ¬ Local (tracks oneShot) := fun h =>
  oneShot_no_pair.2.2 (adaptive_pair h oneShot_no_pair.1 oneShot_no_pair.2.1)

end Destructive

end C2

/-!
# Reduction outside inquiry
Definitions are taken from the corpus; none of the theorems recovered here is used.
-/

namespace C2

/-! ## 5. Forcing a target (`ChoiceSystem.Predecessor`) -/

section Choice
open Cascade.ChoiceSystem.Predecessor
variable {S C T D : Type} (M : ChoiceSys S C) {A : Set S} {s : S}

def moves : Red S := fun s U => s ∈ M.adm ∧ ∃ c, M.en s c ∧ U = M.resp s c

theorem mem_lfp_toward_iff_cov : s ∈ (toward M A).lfp ↔ Cov (moves M) A s := by
  constructor
  · refine fun h => OrderHom.lfp_le (toward M A) (a := {s | Cov (moves M) A s}) ?_ h
    rintro s (h | ⟨ha, c, hc, hr⟩)
    · exact .done h
    · exact Cov.step _ ⟨ha, c, hc, rfl⟩ hr
  · intro h
    induction h with
    | done h => rw [← OrderHom.map_lfp]; exact .inl h
    | step U hU _ ih =>
      obtain ⟨ha, c, hc, rfl⟩ := hU
      rw [← OrderHom.map_lfp]
      exact .inr ⟨ha, c, hc, ih⟩

/-- Recovers `notMem_lfp_toward_iff` (`FiniteObstacles`, not imported). -/
theorem notMem_lfp_toward_iff' : s ∉ (toward M A).lfp ↔
    ∃ D : Set S, s ∈ D ∧ Disjoint D A ∧ ∀ s ∈ D, s ∈ M.adm → ∀ c, M.en s c → (M.resp s c ∩ D).Nonempty := by
  rw [mem_lfp_toward_iff_cov, not_cov_iff]
  refine exists_congr fun D => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s _ => ?_
  exact ⟨fun h ha c hc => h _ ⟨ha, c, hc, rfl⟩, fun h U ⟨ha, c, hc, e⟩ => e ▸ h ha c hc⟩

/-- Recovers `mem_lfp_toward_finite` (`FiniteObstacles`, not imported): its hypothesis says that `moves` is finitary. -/
theorem mem_lfp_toward_finite' (h : ∀ s ∈ M.adm, ∀ c, M.en s c →
      ∃ c', M.en s c' ∧ (M.resp s c').Finite ∧ M.resp s c' ⊆ M.resp s c)
    {A : Set S} {s : S} (hs : s ∈ OrderHom.lfp (toward M A)) :
    ∃ T ⊆ A, T.Finite ∧ s ∈ OrderHom.lfp (toward M T) := by
  simp only [mem_lfp_toward_iff_cov] at *
  refine hs.finite ?_
  rintro s _ ⟨ha, c, hc, rfl⟩
  obtain ⟨c', hc', hf, hr⟩ := h s ha c hc
  exact ⟨_, hr, hf, ha, c', hc', rfl⟩

/-- New for that module: forcing one target, and from there another, forces the other. -/
theorem lfp_toward_trans {B : Set S} (hs : s ∈ (toward M A).lfp) (h : A ⊆ (toward M B).lfp) :
    s ∈ (toward M B).lfp := by
  rw [mem_lfp_toward_iff_cov] at *
  exact hs.trans fun g hg => (mem_lfp_toward_iff_cov M).1 (h hg)

end Choice

/-! ## 6. What the corpus already had, and a parent that fails -/

section Failed
open Cascade.Withdrawal.FiniteReasons

/-- The reductions of a monotone operator settle what `FiniteReasons.reach` reaches: as a closure the parent was
already there, unused by the modules above. -/
theorem mem_reach_iff_cov {α : Type} (F : Set α →o Set α) (A : Set α) (s : α) :
    s ∈ reach F A ↔ Cov (fun s U => s ∈ F U) A s := by
  constructor
  · refine fun h => OrderHom.lfp_le _ (a := {s | Cov (fun s U => s ∈ F U) A s}) ?_ h
    rintro s (h | h)
    · exact .done h
    · exact Cov.step _ h fun _ h => h
  · intro h
    induction h with
    | done h => exact union_subset_reach F A (.inl h)
    | step U hU _ ih => exact union_subset_reach F A (.inr (F.mono ih hU))

open Cascade.Inquiry.DisturbingTests.AdaptivePlans in
/-- Rejected parent: "local reductions need no choice as they go".  Here the tests are local and a strategy finds the
answer, and no list does.  (The last two facts are `IndexThenTest.adaptive_not_fixed`.) -/
theorem local_not_fixed : Local (tracks IndexThenTest.model) ∧
    IndexThenTest.model.adaptive (disagreements (fun _ => True) Prod.snd) ∧
      ¬ IndexThenTest.model.fixed (disagreements (fun _ => True) Prod.snd) :=
  ⟨tracks_local_of_no_effect fun _ _ => rfl, ⟨_, IndexThenTest.adaptive_not_fixed.1⟩, IndexThenTest.adaptive_not_fixed.2⟩

end Failed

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
#print axioms C2.isGreatest_not_derives'
#print axioms C2.in_diff_iff_minimal
#print axioms C2.environments_meet_iff
#print axioms C2.no_adaptive_iff'
#print axioms C2.no_fixed_iff'
#print axioms C2.pools_alternatives
#print axioms C2.last_choice'
#print axioms C2.settled_pair
#print axioms C2.not_settled_of_unsplit
#print axioms C2.oneShot_no_pair
#print axioms C2.adaptive_iff_tracks
#print axioms C2.adaptive_pair
#print axioms C2.oneShot_not_local
#print axioms C2.forall_not_wins_iff'
#print axioms C2.notMem_lfp_toward_iff'
#print axioms C2.mem_lfp_toward_finite'
#print axioms C2.lfp_toward_trans
#print axioms C2.mem_reach_iff_cov
#print axioms C2.local_not_fixed
