import B5Shared
import B5Acting
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Questions about the present with overlapping answers: one list of at most `n ^ 3` operations

`Plan` is a strategy, `SettlesPlan` and `SettlesList` say that a finished record settles the question for good.
`exists_list_le_cube`: `n` states, any acceptability relation; if each starting state has some strategy whose finished
record from there settles, one list of at most `n ^ 3` operations settles from all.
`present_only_long`: without "for good" there is no such bound, already with one answer per state.
-/

namespace S2
open B5
variable {X E Y A : Type*}

/-! ## Definitions -/

/-- States that can be present after the list `w` started in `F` and showed what it shows from `x`. -/
def cell (read : E → X → Y) (eff : E → X → X) (F : Set X) (w : List E) (x : X) : Set X :=
  run eff w '' {y | y ∈ F ∧ readings read eff w y = readings read eff w x}

/-- One answer now, and a way `ans` of answering after any further operations that looks only at which were done. -/
def ForGood (eff : E → X → X) (R : X → A → Prop) (S : Set X) : Prop :=
  ∃ ans : List E → A, ∀ u, ∀ x ∈ S, R (run eff u x) (ans u)

/-- A strategy: stop, or do an operation and go on according to its reading. -/
inductive Plan (E Y : Type*)
  | stop : Plan E Y
  | ask : E → (Y → Plan E Y) → Plan E Y

/-- The operations done from `x`, with the readings shown: the finished record. -/
def Plan.record (read : E → X → Y) (eff : E → X → X) : Plan E Y → X → List (E × Y)
  | .stop, _ => []
  | .ask e k, x => (e, read e x) :: (k (read e x)).record read eff (eff e x)

/-- The state when the strategy stops. -/
def Plan.final (read : E → X → Y) (eff : E → X → X) : Plan E Y → X → X
  | .stop, x => x
  | .ask e k, x => (k (read e x)).final read eff (eff e x)

/-- The finished record of `p` from the starting state `x` settles the question for good. -/
def SettlesPlanAt (read : E → X → Y) (eff : E → X → X) (R : X → A → Prop) (p : Plan E Y) (x : X) : Prop :=
  ForGood eff R (p.final read eff '' {y | p.record read eff y = p.record read eff x})

def SettlesList (read : E → X → Y) (eff : E → X → X) (R : X → A → Prop) (w : List E) : Prop :=
  ∀ x, ForGood eff R (cell read eff Set.univ w x)

variable {read : E → X → Y} {eff : E → X → X} {F : Set X} {R : X → A → Prop} {w v : List E} {x y : X}

/-- In the words of `Shared`: whatever is done, the resulting states share an answer. -/
theorem forGood_iff {S : Set X} : ForGood eff R S ↔ ∀ u, Shared R (run eff u '' S) := by
  simp only [ForGood, Shared, Set.forall_mem_image]
  exact ⟨fun ⟨a, h⟩ u => ⟨a u, h u⟩, fun h => ⟨fun u => (h u).choose, fun u => (h u).choose_spec⟩⟩

theorem ForGood.mono {S T : Set X} (h : ForGood eff R S) (hT : T ⊆ S) : ForGood eff R T :=
  h.imp fun _ ha u x hx => ha u x (hT hx)

theorem ForGood.image {S : Set X} (h : ForGood eff R S) (e : E) : ForGood eff R (eff e '' S) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨fun u => a (e :: u), fun u => by rintro _ ⟨x, hx, rfl⟩; exact ha (e :: u) x hx⟩

/-- A fixed list is a strategy that ignores the readings. -/
def fixed : List E → Plan E Y
  | [] => .stop
  | e :: w => .ask e fun _ => fixed w

theorem settlesList_iff_fixed : SettlesList read eff R w ↔ ∀ x, SettlesPlanAt read eff R (fixed w) x := by
  have hf (w : List E) (x) : (fixed w).final read eff x = run eff w x := by
    induction w generalizing x with
    | nil => rfl
    | cons e w ih => exact ih _
  have hr (w : List E) (x y) : (fixed w).record read eff x = (fixed w).record read eff y ↔
      readings read eff w x = readings read eff w y := by
    induction w generalizing x y with
    | nil => simp [fixed, Plan.record, readings]
    | cons e w ih => simp [fixed, Plan.record, readings, ih]
  simp only [SettlesList, SettlesPlanAt, cell, hr, Set.mem_univ, true_and]
  exact forall_congr' fun x => by rw [show (fixed w).final read eff = run eff w from funext (hf w)]

/-- From one starting state, a strategy does no more than the list of operations it does there. -/
theorem exists_list_of_plan (p : Plan E Y) (x : X) : ∃ w : List E, ∀ y, readings read eff w y = readings read eff w x →
    p.record read eff y = p.record read eff x ∧ p.final read eff y = run eff w y := by
  induction p generalizing x with
  | stop => exact ⟨[], fun _ _ => ⟨rfl, rfl⟩⟩
  | ask e k ih =>
    obtain ⟨w, hw⟩ := ih (read e x) (eff e x)
    refine ⟨e :: w, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := List.cons.inj hy
    obtain ⟨h3, h4⟩ := hw _ h2
    exact ⟨by simp only [Plan.record, h1, h3], by simp only [Plan.final, h1]; exact h4⟩

/-! ## States one can always come back to -/

/-- `x` can be reached again whatever is done. -/
def Recurrent (eff : E → X → X) (x : X) : Prop := ∀ u, ∃ z, run eff z (run eff u x) = x

theorem Recurrent.run (h : Recurrent eff x) (w : List E) : Recurrent eff (run eff w x) := fun u => by
  obtain ⟨z, hz⟩ := h (w ++ u)
  exact ⟨z ++ w, by rw [run_append, ← run_append (w := w), hz]⟩

theorem exists_recurrent (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) (hx : x ∈ F) :
    ∃ w, Recurrent eff (run eff w x) := by
  let r (y : X) : Set X := {z | ∃ u, run eff u y = z}
  have hr {y} (hy : y ∈ F) : (r y).Finite := hF.subset (by rintro _ ⟨u, rfl⟩; exact run_mem hcl hy)
  obtain ⟨w, hw⟩ : ∃ w, ∀ w', (r (B5.run eff w x)).ncard ≤ (r (B5.run eff w' x)).ncard := by
    let c (w : List E) : ℕ := (r (B5.run eff w x)).ncard
    exact ⟨Function.argmin c, fun w' => Function.argmin_le c w'⟩
  refine ⟨w, fun u => ?_⟩
  have hs : r (B5.run eff u (B5.run eff w x)) ⊆ r (B5.run eff w x) := by
    rintro _ ⟨z, rfl⟩; exact ⟨u ++ z, run_append⟩
  have := Set.eq_of_subset_of_ncard_le hs (by rw [← run_append]; exact hw _) (hr (run_mem hcl hx))
  exact this.ge (⟨[], rfl⟩ : B5.run eff w x ∈ r (B5.run eff w x))

/-- One list brings every state of `F` to a recurrent one. -/
theorem exists_all_recurrent (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) :
    ∃ w : List E, w.length ≤ F.ncard * (F.ncard - 1) ∧ ∀ x ∈ F, Recurrent eff (run eff w x) := by
  classical
  suffices ∀ S : Finset X, (S : Set X) ⊆ F →
      ∃ w : List E, w.length ≤ S.card * (F.ncard - 1) ∧ ∀ x ∈ S, Recurrent eff (run eff w x) by
    obtain ⟨w, h1, h2⟩ := this hF.toFinset (by simp)
    exact ⟨w, by rwa [← Set.ncard_eq_toFinset_card F hF] at h1, fun x hx => h2 x (by simpa using hx)⟩
  intro S hS
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert a S ha ih =>
    simp only [Finset.coe_insert, Set.insert_subset_iff] at hS
    obtain ⟨w, hl, hw⟩ := ih hS.2
    obtain ⟨v, hv, hr⟩ := exists_run_short hF hcl (run_mem (w := w) hcl hS.1) (exists_recurrent hF hcl (run_mem hcl hS.1))
    refine ⟨w ++ v, by rw [Finset.card_insert_of_notMem ha, List.length_append, add_mul]; omega, fun x hx => ?_⟩
    rw [run_append]
    rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [hr, (hw x hx).run v]

/-! ## Lists after which nothing more can be told apart or made alike -/

/-- After `v`, two states of `D` with one record are never told apart later, and never meet unless they have met. -/
def Rigid (read : E → X → Y) (eff : E → X → X) (D : Set X) (v : List E) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, readings read eff v x = readings read eff v y → ∀ z,
    readings read eff z (run eff v x) = readings read eff z (run eff v y) ∧
      (run eff z (run eff v x) = run eff z (run eff v y) → run eff v x = run eff v y)

theorem exists_rigid (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) :
    ∃ v : List E, v.length ≤ (F.ncard - 1) * F.ncard ^ 2 ∧ Rigid read eff F v := by
  classical
  let K (w : List E) : Finset (List Y × X) := hF.toFinset.image fun x => (readings read eff w x, run eff w x)
  let Q (w : List E) : Finset (List Y) := hF.toFinset.image fun x => readings read eff w x
  have hKQ (w) : (Q w).card ≤ (K w).card := by
    rw [show Q w = (K w).image Prod.fst by simp [Q, K, Finset.image_image, Function.comp_def]]
    exact Finset.card_image_le
  -- a list that is not rigid goes on, within `n ^ 2` operations, to one with fewer states or more records
  have step (w : List E) (hw : ¬ Rigid read eff F w) : ∃ v : List E, v.length ≤ F.ncard ^ 2 ∧
      (K (w ++ v)).card + (Q w).card < (K w).card + (Q (w ++ v)).card := by
    simp only [Rigid, not_forall] at hw
    obtain ⟨x, hx, y, hy, hxy, z, hz⟩ := hw
    have hne : run eff w x ≠ run eff w y := fun h => hz (by simp [h])
    let eff2 (e : E) (p : X × X) : X × X := (eff e p.1, eff e p.2)
    have hrun (w : List E) (p : X × X) : run eff2 w p = (run eff w p.1, run eff w p.2) := by
      induction w generalizing p with
      | nil => rfl
      | cons e w ih => exact ih _
    obtain ⟨u, hu, hG⟩ := exists_run_short (eff := eff2) (x := (run eff w x, run eff w y)) (hF.prod hF)
      (fun e p hp => ⟨hcl e _ hp.1, hcl e _ hp.2⟩) ⟨run_mem hcl hx, run_mem hcl hy⟩
      (G := fun p => p.1 = p.2 ∨ ∃ e, read e p.1 ≠ read e p.2) (by
        by_cases hr : readings read eff z (run eff w x) = readings read eff z (run eff w y)
        · refine ⟨z, .inl ?_⟩
          rw [hrun]
          by_contra hn
          exact hz ⟨hr, fun h => absurd h hn⟩
        · obtain ⟨u, e, hu⟩ := exists_read_ne hr
          exact ⟨u, .inr ⟨e, by rw [hrun]; exact hu⟩⟩)
    rw [Set.ncard_prod, ← pow_two] at hu
    rw [hrun] at hG
    obtain ⟨v, hv, hv'⟩ : ∃ v : List E, v.length ≤ F.ncard ^ 2 ∧
        (readings read eff v (run eff w x) = readings read eff v (run eff w y) →
          run eff v (run eff w x) = run eff v (run eff w y)) := by
      obtain hG | ⟨e, he⟩ := hG
      · exact ⟨u, hu.le, fun _ => hG⟩
      · exact ⟨u ++ [e], by simpa using hu, fun hr =>
          absurd (List.cons.inj (readings_append_eq_iff.1 hr).2).1 he⟩
    let f (k : List Y × X) : List Y × X := (k.1 ++ readings read eff v k.2, run eff v k.2)
    have hK : K (w ++ v) = (K w).image f := by
      simp only [K, Finset.image_image]
      exact Finset.image_congr fun x _ => by simp [f, readings_append]
    have hQ : Q w = (Q (w ++ v)).image (List.take w.length) := by
      simp only [Q, Finset.image_image]
      refine Finset.image_congr fun x _ => ?_
      simp only [Function.comp_apply]
      rw [readings_append, List.take_left' length_readings]
    have h1 : (K (w ++ v)).card ≤ (K w).card := hK ▸ Finset.card_image_le
    have h2 : (Q w).card ≤ (Q (w ++ v)).card := by
      conv_lhs => rw [hQ]
      exact Finset.card_image_le
    have mK (z) (hz : z ∈ F) : (readings read eff w z, run eff w z) ∈ (K w : Set _) := by
      simpa [K] using ⟨z, hz, rfl, rfl⟩
    have mQ (z) (hz : z ∈ F) : readings read eff (w ++ v) z ∈ (Q (w ++ v) : Set _) := by
      simpa [Q] using ⟨z, hz, rfl⟩
    refine ⟨v, hv, ?_⟩
    by_cases hr : readings read eff v (run eff w x) = readings read eff v (run eff w y)
    · have : (K (w ++ v)).card ≠ (K w).card := fun hc => hne (Prod.mk.inj
        (Finset.card_image_iff.1 (hK ▸ hc) (mK x hx) (mK y hy) (by simp only [f, hxy, hr, hv' hr]))).2
      omega
    · have : (Q w).card ≠ (Q (w ++ v)).card := fun hc => hr (readings_append_eq_iff.1
        (Finset.card_image_iff.1 (hQ ▸ hc) (mQ x hx) (mQ y hy) (by
          rw [readings_append, readings_append, List.take_left' length_readings, List.take_left' length_readings,
            hxy]))).2
      omega
  have main (m : ℕ) (w : List E) (hm : (K w).card ≤ (Q w).card + m) :
      ∃ v : List E, v.length ≤ m * F.ncard ^ 2 ∧ Rigid read eff F (w ++ v) := by
    induction m generalizing w with
    | zero =>
      refine ⟨[], by simp, ?_⟩
      by_contra hc
      rw [List.append_nil] at hc
      obtain ⟨v, -, hv⟩ := step w hc
      have := hKQ (w ++ v)
      omega
    | succ m ih =>
      by_cases hc : Rigid read eff F w
      · exact ⟨[], by simp, by simpa using hc⟩
      obtain ⟨v, hl, hv⟩ := step w hc
      obtain ⟨v', hl', hv'⟩ := ih (w ++ v) (by omega)
      exact ⟨v ++ v', by rw [List.length_append, add_mul, one_mul]; omega, by simpa using hv'⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨[], by simp, by simp [Rigid]⟩
  obtain ⟨v, hl, hv⟩ := main (F.ncard - 1) [] (by
    have h1 : (K []).card ≤ F.ncard := by
      rw [Set.ncard_eq_toFinset_card F hF]; exact Finset.card_image_le
    have h2 : 0 < (Q []).card := Finset.card_pos.2 ⟨[], by simpa [Q, readings] using ⟨x0, hx0⟩⟩
    omega)
  exact ⟨v, hl, by simpa using hv⟩

/-! ## The bound -/

/-- Among recurrent states every group left by a rigid list can be brought back onto itself from wherever it is taken;
so if it can be brought into `G` at all, it is in `G`. -/
theorem Rigid.cell_mem {G : Set (Set X)} (hdown : ∀ S ∈ G, ∀ T ⊆ S, T ∈ G) (heff : ∀ e, ∀ S ∈ G, eff e '' S ∈ G)
    {D : Set X} (hD : D.Finite) (hcl : ∀ e, ∀ x ∈ D, eff e x ∈ D) (hrec : ∀ x ∈ D, Recurrent eff x)
    (hv : Rigid read eff D v) (hx : x ∈ D) (h : ∃ w, cell read eff D w (run eff v x) ∈ G) :
    cell read eff D v x ∈ G := by
  obtain ⟨w, hw⟩ := h
  have hG (u : List E) : ∀ S ∈ G, run eff u '' S ∈ G := by
    induction u with
    | nil => intro S hS; rwa [show run eff [] '' S = S from Set.image_id S]
    | cons e u ih => intro S hS; have := ih _ (heff e S hS); rwa [Set.image_image] at this
  obtain ⟨z, hz⟩ := hrec x hx (v ++ w)
  rw [run_append] at hz
  set C := cell read eff D v x with hC
  have hsub : run eff w '' C ⊆ cell read eff D w (run eff v x) := by
    rintro _ ⟨_, ⟨y, ⟨hy, hr⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨run_mem hcl hy, (hv y hy x hx hr w).1⟩, rfl⟩
  have hmaps : Set.MapsTo (run eff (w ++ (z ++ v))) C C := by
    rintro _ ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨run eff z (run eff w (run eff v y)), ⟨run_mem hcl (run_mem hcl (run_mem hcl hy)), ?_⟩, by
      simp only [run_append]⟩
    have := (hv y hy x hx hr (w ++ (z ++ v))).1
    have := (readings_append_eq_iff.1 (readings_append_eq_iff.1 this).2).2
    rwa [hz] at this
  have hinj : Set.InjOn (run eff (w ++ (z ++ v))) C := by
    rintro _ ⟨y, ⟨hy, hr⟩, rfl⟩ _ ⟨y', ⟨hy', hr'⟩, rfl⟩ he
    exact (hv y hy y' hy' (hr.trans hr'.symm) _).2 he
  have hfin : C.Finite := (hD.subset (Set.sep_subset D _)).image _
  have hsurj : run eff (w ++ (z ++ v)) '' C = C :=
    Set.eq_of_subset_of_ncard_le hmaps.image_subset hinj.ncard_image.ge hfin
  rw [← hsurj, show run eff (w ++ (z ++ v)) '' C = run eff (z ++ v) '' (run eff w '' C) by
    rw [Set.image_image]; exact Set.image_congr fun _ _ => run_append]
  exact hG _ _ (hdown _ hw _ hsub)

/-- **Any question that smaller groups inherit and operations keep.**  On a finite family that the operations do not leave,
if from each state some list settles, one list of at most `n ^ 3 - n` operations settles from all. -/
theorem exists_list_cube {G : Set (Set X)} (hdown : ∀ S ∈ G, ∀ T ⊆ S, T ∈ G) (heff : ∀ e, ∀ S ∈ G, eff e '' S ∈ G)
    (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, eff e x ∈ F) (h : ∀ x ∈ F, ∃ w, cell read eff F w x ∈ G) :
    ∃ w : List E, w.length ≤ F.ncard ^ 3 - F.ncard ∧ ∀ x ∈ F, cell read eff F w x ∈ G := by
  obtain ⟨z, hzl, hz⟩ := exists_all_recurrent hF hcl
  let D : Set X := {x | x ∈ F ∧ Recurrent eff x}
  have hDF : D ⊆ F := fun _ h => h.1
  have hDcl : ∀ e, ∀ x ∈ D, eff e x ∈ D := fun e x hx => ⟨hcl e x hx.1, hx.2.run [e]⟩
  obtain ⟨v, hvl, hv⟩ := exists_rigid (read := read) (hF.subset hDF) hDcl
  refine ⟨z ++ v, ?_, fun x hx => ?_⟩
  · have hd : D.ncard ≤ F.ncard := Set.ncard_le_ncard hDF hF
    have h1 : (D.ncard - 1) * D.ncard ^ 2 ≤ (F.ncard - 1) * F.ncard ^ 2 := by gcongr
    rw [List.length_append]
    refine (add_le_add hzl (hvl.trans h1)).trans ?_
    generalize F.ncard = n
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; exact Nat.le_sub_of_add_le (by ring_nf; omega)
  · have hzx : run eff z x ∈ D := ⟨run_mem hcl hx, hz x hx⟩
    refine hdown _ (hv.cell_mem hdown heff (hF.subset hDF) hDcl (fun _ h => h.2) hzx ?_) _ ?_
    · obtain ⟨w, hw⟩ := h (run eff v (run eff z x)) (run_mem hcl hzx.1)
      exact ⟨w, hdown _ hw _ (Set.image_mono fun y hy => ⟨hDF hy.1, hy.2⟩)⟩
    · rintro _ ⟨y, ⟨hy, hr⟩, rfl⟩
      exact ⟨run eff z y, ⟨⟨run_mem hcl hy, hz y hy⟩, (readings_append_eq_iff.1 hr).2⟩, run_append.symm⟩

/-- **The answer.**  `n` states, any acceptable answers.  If from each starting state the finished record of some strategy
settles the question for good, one fixed list of at most `n ^ 3 - n` operations settles it for good. -/
theorem exists_list_le_cube [Finite X] (h : ∀ x, ∃ p : Plan E Y, SettlesPlanAt read eff R p x) :
    ∃ w : List E, w.length ≤ Nat.card X ^ 3 - Nat.card X ∧ SettlesList read eff R w := by
  obtain ⟨w, hl, hw⟩ := exists_list_cube (read := read) (eff := eff) (F := Set.univ) (G := {S | ForGood eff R S})
    (fun _ hS _ hT => ForGood.mono hS hT) (fun e _ hS => ForGood.image hS e) Set.finite_univ (fun _ _ _ => trivial)
    (fun x _ => by
      obtain ⟨p, hp⟩ := h x
      obtain ⟨w, hw⟩ := exists_list_of_plan (read := read) (eff := eff) p x
      refine ⟨w, ForGood.mono hp ?_⟩
      rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      exact ⟨y, (hw y hy).1, (hw y hy).2⟩)
  exact ⟨w, by rwa [Set.ncard_univ] at hl, fun x => hw x trivial⟩

/-! ## Where the bound comes from: two systems that need long lists

Tracks of lengths `p i`, coprime in pairs, turn together, next to one state `none` that stays.  Every state has ONE
acceptable answer and nothing is ever shown.  With the first `k` primes as lengths, `∏ p i` is not bounded by a
polynomial in the number `1 + ∑ p i` of states. -/

section Tracks
variable {k : ℕ} (p : Fin k → ℕ)

theorem prod_le_of_last (hp : Pairwise (Function.onFun Nat.Coprime p)) {m : ℕ}
    (h : ∀ i, (m : ZMod (p i)) + 1 = 0) : ∏ i, p i ≤ m + 1 :=
  Nat.le_of_dvd m.succ_pos (Fintype.prod_dvd_of_isRelPrime (fun i j hij => Nat.coprime_iff_isRelPrime.1 (hp hij)) fun i =>
    (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact h i))

/-- `true` turns every track by one, `false` puts every track at `0`. -/
def turn : Bool → Option (Σ i, ZMod (p i)) → Option (Σ i, ZMod (p i))
  | _, none => none
  | true, some ⟨i, j⟩ => some ⟨i, j + 1⟩
  | false, some ⟨i, _⟩ => some ⟨i, 0⟩

/-- Is the track at its last place?  For `none` the answer is yes. -/
def last : Option (Σ i, ZMod (p i)) → Prop
  | none => True
  | some ⟨_, j⟩ => j + 1 = 0

theorem card_tracks (h : ∀ i, 2 ≤ p i) : Nat.card (Option (Σ i, ZMod (p i))) = 1 + ∑ i, p i := by
  have (i : Fin k) : NeZero (p i) := ⟨by have := h i; omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma, add_comm]
  simp only [ZMod.card]

/-- **For the present only, long lists are needed**: all states may be the start, the question has one answer in each,
and the shortest list after which the present answer is known has `∏ p i` operations. -/
theorem present_only_long [NeZero k] (h2 : ∀ i, 2 ≤ p i) (hp : Pairwise (Function.onFun Nat.Coprime p)) :
    (∃ w : List Bool, w.length = ∏ i, p i ∧ Shared (fun x a => last p x = a) (Set.range (run (turn p) w))) ∧
      ∀ w : List Bool, Shared (fun x a => last p x = a) (Set.range (run (turn p) w)) → ∏ i, p i ≤ w.length := by
  have hnone (w : List Bool) : run (turn p) w none = none := by
    induction w with
    | nil => rfl
    | cons e w ih => cases e <;> exact ih
  have hturn (m : ℕ) (i) (j : ZMod (p i)) : run (turn p) (List.replicate m true) (some ⟨i, j⟩) = some ⟨i, j + m⟩ := by
    induction m generalizing j with
    | zero => simp [run]
    | succ m ih =>
      refine (ih (j + 1)).trans ?_
      push_cast
      rw [add_assoc, add_comm (1 : ZMod (p i))]
  have hpos : 0 < ∏ i, p i := Finset.prod_pos fun i _ => by have := h2 i; omega
  refine ⟨⟨false :: List.replicate (∏ i, p i - 1) true, by simp; omega, True, ?_⟩, fun w hw => ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [eq_iff_iff, iff_true]
    rcases x with _ | ⟨i, j⟩
    · rw [hnone]; trivial
    · have : run (turn p) (false :: List.replicate (∏ i, p i - 1) true) (some ⟨i, j⟩) = _ := hturn _ i 0
      rw [this]
      change (0 : ZMod (p i)) + ((∏ i, p i - 1 : ℕ) : ZMod (p i)) + 1 = 0
      rw [zero_add, ← Nat.cast_add_one, Nat.sub_add_cancel hpos, ZMod.natCast_eq_zero_iff]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  · have key : (∃ m, m + 1 ≤ w.length ∧ ∀ i j, run (turn p) w (some ⟨i, j⟩) = some ⟨i, (m : ZMod (p i))⟩) ∨
        ∀ i j, run (turn p) w (some ⟨i, j⟩) = some ⟨i, j + w.length⟩ := by
      clear hw
      induction w using List.reverseRecOn with
      | nil => right; intro i j; simp [run]
      | append_singleton w e ih =>
        cases e with
        | false =>
          left
          refine ⟨0, by simp, fun i j => ?_⟩
          rw [run_append]
          obtain ⟨m, -, h⟩ | h := ih <;> rw [h] <;> simp [run, turn]
        | true =>
          obtain ⟨m, hm, h⟩ | h := ih
          · left; exact ⟨m + 1, by simpa using hm, fun i j => by rw [run_append, h]; simp [run, turn]⟩
          · right; intro i j; rw [run_append, h]; simp [run, turn, add_assoc]
    obtain ⟨a, ha⟩ := hw
    have h1 := ha _ ⟨none, hnone w⟩
    have hl (i j) : last p (run (turn p) w (some ⟨i, j⟩)) := by
      rw [ha _ ⟨_, rfl⟩, ← h1]; trivial
    obtain ⟨m, hm, h⟩ | h := key
    · refine (prod_le_of_last p hp fun i => ?_).trans hm
      have := hl i 0
      rwa [h] at this
    · have := hl 0 (-(w.length : ZMod (p 0)))
      rw [h] at this
      have h0 : (0 : ZMod (p 0)) + 1 = 0 := by simpa [last] using this
      have := (ZMod.natCast_eq_zero_iff 1 (p 0)).1 (by simpa using h0)
      have := Nat.le_of_dvd one_pos this
      have := h2 0
      omega

/-- As before, but `false` now stops everything and leaves only whether the track was at its last place. -/
def halt : Bool → Option (Σ i, ZMod (p i)) ⊕ Prop → Option (Σ i, ZMod (p i)) ⊕ Prop
  | true, .inl x => .inl (turn p true x)
  | false, .inl x => .inr (last p x)
  | _, .inr b => .inr b

/-- **From some of the states only, long lists are needed even for good**: the start is known to be `none` or the place
`0` of a track, which `true` does not respect; the one answer is what the state shows after stopping. -/
theorem some_starts_long (hp : Pairwise (Function.onFun Nat.Coprime p)) (w : List Bool)
    (h : ForGood (halt p) (fun x a => x.getRight? = a)
      (run (halt p) w '' (insert (.inl none) (Set.range fun i => .inl (some ⟨i, 0⟩))))) : ∏ i, p i ≤ w.length + 1 := by
  obtain ⟨a, ha⟩ := h
  have hr (w : List Bool) (b : Prop) : run (halt p) w (.inr b) = .inr b := by
    induction w with
    | nil => rfl
    | cons e w ih => cases e <;> exact ih
  have hnone (w : List Bool) : run (halt p) [false] (run (halt p) w (.inl none)) = .inr True := by
    induction w with
    | nil => rfl
    | cons e w ih =>
      cases e
      · exact congrArg _ (hr w True)
      · exact ih
  have key (m : ℕ) (h : ∀ i, run (halt p) [false] (run (halt p) w (.inl (some ⟨i, (m : ZMod (p i))⟩))) = .inr True) :
      ∏ i, p i ≤ m + w.length + 1 := by
    clear ha
    induction w generalizing m with
    | nil => exact prod_le_of_last p hp fun i => of_eq_true (Sum.inr.inj (h i))
    | cons e w ih =>
      cases e with
      | false =>
        refine (prod_le_of_last p hp (m := m) fun i => of_eq_true (Sum.inr.inj (Eq.trans ?_ (h i)))).trans (by simp)
        exact (congrArg (run (halt p) [false]) (hr w ((m : ZMod (p i)) + 1 = 0))).symm
      | true =>
        have := ih (m + 1) fun i => by push_cast; exact h i
        simp only [List.length_cons]; omega
  have h1 := ha [false] _ ⟨_, .inl rfl, rfl⟩
  rw [hnone] at h1
  have := key 0 fun i => by
    have h2 := ha [false] _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩
    rw [← h1] at h2
    have h3 (y : Option (Σ i, ZMod (p i)) ⊕ Prop) (h : y.getRight? = (Sum.inr True : Option (Σ i, ZMod (p i)) ⊕ Prop).getRight?) :
        y = .inr True := by
      cases y with
      | inl => simp at h
      | inr b => simpa using h
    simpa using h3 _ h2
  simpa using this

end Tracks

end S2

#print axioms S2.settlesList_iff_fixed
#print axioms S2.forGood_iff
#print axioms S2.exists_list_cube
#print axioms S2.exists_list_le_cube
#print axioms S2.card_tracks
#print axioms S2.present_only_long
#print axioms S2.some_starts_long
