import Open
import AllLengths
import Sharper
import LocalSafety
set_option autoImplicit false

namespace MT

/-! ## P1: from `E1.dynCompat_of_choose` -/
theorem run_eq_walk {X E : Type} (d : E → X → X) (w : List E) : ∀ x, E1.run d w x = Trial.walk d w x := by
  induction w with
  | nil => exact fun _ => rfl
  | cons e w ih => exact fun x => ih (d e x)

theorem p1 : Paused.P1 := by
  intro X Y E _ A d ht x y h w
  have := E1.dynCompat_of_choose (step := d) (A := fun x => {a | A x a}) (fun x => ht x) (x := x) (y := y) (fun s hs => by
    rw [run_eq_walk, run_eq_walk]
    refine h s (hs.trans ?_)
    rw [Nat.choose_two_right]
    refine (Nat.sub_le _ _).trans (Nat.div_le_div_right ?_)
    rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have := this w
  rw [run_eq_walk, run_eq_walk] at this
  exact this

/-! ## P2: from `Successor.merge` -/
theorem p2 : Paused.P2 := by
  classical
  intro S A _ act h
  have := Fintype.ofFinite S
  rcases isEmpty_or_nonempty S with hS | ⟨⟨a⟩⟩
  · exact ⟨[], by simp, fun s => hS.elim s⟩
  obtain ⟨w, hl, hw⟩ := Successor.merge (eff := act) (F := (Finset.univ : Finset S)) fun _ _ _ => Finset.mem_univ _
  refine ⟨w, ?_, fun s s' => ?_⟩
  · have h1 : 1 ≤ (Finset.univ.image (Acts.after act w)).card := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    rw [Finset.card_univ] at hl
    rw [Nat.card_eq_fintype_card]
    generalize Fintype.card S = n at hl
    have h2 : n.choose 2 * 2 ≤ n * n := by
      rw [Nat.choose_two_right]; exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc 2 * w.length ≤ 2 * (n * n.choose 2) := Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      _ = n * (n.choose 2 * 2) := by ring
      _ ≤ n * (n * n) := Nat.mul_le_mul_left _ h2
      _ = n ^ 3 := by ring
  · by_contra hne
    obtain ⟨u, hu⟩ := h (Acts.after act w s) (Acts.after act w s')
    exact hw s (Finset.mem_univ _) s' (Finset.mem_univ _) hne u hu

/-! ## P3: false, by `VG.One.infinite_fails`; true for finitely many deeds, by `VG.One.all_lengths` -/
@[instance_reducible] def triv (X : Type) : MulAction Unit X := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }

theorem not_p3 : ¬ Paused.P3 := by
  intro h
  let i1 := triv Bool
  let i2 := triv Unit
  let i3 := triv ℕ
  have := @h Unit Bool Unit ℕ _ i1 i2 i3 VG.One.late (fun g h l y hy => by
    change y ∈ VG.One.late h (l.map fun x => x); simpa using hy) ⊤ (fun _ _ _ _ => trivial) (fun n => by
    obtain ⟨f, h1, h2⟩ := VG.One.infinite_fails.1 n
    exact ⟨fun _ => f, fun _ _ _ => rfl, fun g _ l => by
      change f (l.map fun x => x) = f l; simp, h1, h2⟩)
  obtain ⟨f, h1, -, h3, h4⟩ := this
  refine VG.One.infinite_fails.2 ⟨f true, fun h l => ?_, fun h l x hx => ?_⟩
  · rw [h1 true h trivial]; exact h3 h l
  · rw [h1 true h trivial] at hx ⊢; exact h4 h l x hx

/-- P3 with finitely many deeds. -/
theorem p3_finite : ∀ (G H S Y : Type) [Finite Y] [Group G] [MulAction G H] [MulAction G S] [MulAction G Y] (A : H → List S → Set Y),
    G1.MovesT G A → ∀ E : Setoid H, G1.Inv G E → (∀ n, G1.Linked G A E n) →
    ∃ f : H → List S → Y, (∀ h h', E h h' → f h = f h') ∧ (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧
      (∀ h l, f h l ∈ A h l) ∧ G1.Keeps A f :=
  fun _ _ _ _ _ _ _ _ _ _ hA _ hE h => (VG.One.all_lengths hA hE).1 h

/-! ## P4: directly; the idea (one pair after another) is that of `Acts.exists_settles` -/
section P4
open RC
variable {S A O I Q : Type} {D : Device S A O}

theorem all_pairs [DecidableEq I] (q : I → Q) (f : I → S) (C : Finset I)
    (h : ∀ P ⊆ C, P.card ≤ 2 → ∀ u, ∀ x ∈ P, Forces D (Settles q) (cell D P f u x) (fun y => run D u (f y))) (u : List A) :
    ∃ w : List A, ∀ x ∈ C, ∀ y ∈ C, tr D (u ++ w) (f x) = tr D (u ++ w) (f y) → q x = q y := by
  have key : ∀ L : List (I × I), (∀ p ∈ L, p.1 ∈ C ∧ p.2 ∈ C) →
      ∃ w : List A, ∀ p ∈ L, tr D (u ++ w) (f p.1) = tr D (u ++ w) (f p.2) → q p.1 = q p.2 := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], by simp⟩
    | cons p L ih =>
      intro hL
      obtain ⟨w, hw⟩ := ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
      obtain ⟨x, y⟩ := p
      have hp : x ∈ C ∧ y ∈ C := hL (x, y) (by simp)
      have hx : x ∈ ({x, y} : Finset I) := by simp
      obtain ⟨v, hv⟩ := (h {x, y} (by simp [Finset.insert_subset_iff, hp.1, hp.2]) Finset.card_le_two (u ++ w) x hx).play x (mem_cell.2 ⟨hx, rfl⟩)
      rw [cell_append] at hv
      refine ⟨w ++ v, List.forall_mem_cons.2 ⟨fun e => ?_, fun p hp e => ?_⟩⟩
      · rw [← List.append_assoc] at e
        exact hv x (mem_cell.2 ⟨hx, rfl⟩) y (mem_cell.2 ⟨by simp, e.symm⟩)
      · rw [← List.append_assoc] at e
        exact hw p hp ((tr_append_iff D _ _ _ _).1 e).1
  obtain ⟨w, hw⟩ := key (C ×ˢ C).toList fun p hp => Finset.mem_product.1 (Finset.mem_toList.1 hp)
  exact ⟨w, fun x hx y hy => hw (x, y) (Finset.mem_toList.2 (Finset.mk_mem_product hx hy))⟩

theorem p4 : Paused.P4 := by
  classical
  intro S A O I Q D q C f h
  refine ⟨fun u x hx => ?_, all_pairs q f C h []⟩
  obtain ⟨w, hw⟩ := all_pairs q f C h u
  refine Forces.word w ⟨x, mem_cell.2 ⟨hx, rfl⟩⟩ fun y hy => .done fun a ha b hb => ?_
  have hy := mem_cell.1 hy
  have e : cell D C f u x = cell D C f u y := by ext z; simp only [mem_cell, hy.2]
  rw [e, cell_append] at ha hb
  have ha := mem_cell.1 ha; have hb := mem_cell.1 hb
  exact hw a ha.1 b hb.1 (ha.2.trans hb.2.symm)
end P4
end MT

namespace MT
open Acts

/-! ## P6: `n` places in a row; act `0` looks at place `0`, act `k + 1` exchanges the places `k` and `k + 1` -/
namespace Row
variable {n : ℕ}
def read (e : ℕ) (x : Fin n) : Bool := decide (e = 0 ∧ x.1 = 0)
def mv (e x : ℕ) : ℕ := if e = 0 then x else if x = e then e - 1 else if x + 1 = e then e else x
def eff (e : ℕ) (x : Fin n) : Fin n := if h : e < n then ⟨mv e x, by have := x.2; unfold mv; split_ifs <;> omega⟩ else x

theorem eff_inj (e : ℕ) : Function.Injective (eff e : Fin n → Fin n) := by
  intro x y h
  unfold eff at h
  split_ifs at h with he
  · have := congrArg Fin.val h
    simp only [mv] at this
    apply Fin.ext
    split_ifs at this <;> omega
  · exact h

theorem after_inj (w : List ℕ) : Function.Injective (after eff w : Fin n → Fin n) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons e w ih => exact fun x y h => eff_inj e (ih h)

/-- Places seen by the list need, together, a list as long as the sum of their distances. -/
theorem cost : ∀ (w : List ℕ) (T : Finset (Fin n)), (∀ x ∈ T, true ∈ readings read eff w x) → ∑ x ∈ T, (x.1 + 1) ≤ w.length := by
  intro w
  induction w with
  | nil =>
    intro T h
    obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa [readings] using h x hx
    simp
  | cons e w ih =>
    intro T h
    rw [List.length_cons]
    by_cases he : e = 0
    · subst he
      have e0 : ∀ x : Fin n, eff 0 x = x := fun x => by unfold eff mv; simp
      have h' := ih (T.filter fun x => x.1 ≠ 0) fun x hx => by
        have hx := Finset.mem_filter.1 hx
        have := h x hx.1
        simpa [readings, read, hx.2, e0] using this
      have s := Finset.sum_filter_add_sum_filter_not T (fun x : Fin n => x.1 ≠ 0) (fun x => x.1 + 1)
      have z : ∑ x ∈ T.filter (fun x : Fin n => ¬ x.1 ≠ 0), (x.1 + 1) ≤ 1 := by
        have c : (T.filter (fun x : Fin n => ¬ x.1 ≠ 0)).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
          have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; apply Fin.ext; omega
        calc _ = ∑ x ∈ T.filter (fun x : Fin n => ¬ x.1 ≠ 0), 1 := Finset.sum_congr rfl fun x hx => by
              have := (Finset.mem_filter.1 hx).2; omega
          _ ≤ 1 := by simpa using c
      omega
    · have h' := ih (T.image (eff e)) fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        simpa [readings, read, he] using h x hx
      rw [Finset.sum_image fun x _ y _ h => eff_inj e h] at h'
      have one : ∑ x ∈ T, (if x.1 = e then 1 else 0) ≤ 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_le_one.2 fun a ha b hb => by
          have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; apply Fin.ext; omega
      have le : ∑ x ∈ T, (x.1 + 1) ≤ ∑ x ∈ T, (((eff e x).1 + 1) + if x.1 = e then 1 else 0) :=
        Finset.sum_le_sum fun x _ => by unfold eff mv; split_ifs <;> simp <;> omega
      have sp : ∑ x ∈ T, (((eff e x).1 + 1) + if x.1 = e then 1 else 0) = ∑ x ∈ T, ((eff e x).1 + 1) + ∑ x ∈ T, (if x.1 = e then 1 else 0) :=
        Finset.sum_add_distrib
      omega

theorem unseen : ∀ (w : List ℕ) (x y : Fin n), true ∉ readings read eff w x → true ∉ readings read eff w y →
    readings read eff w x = readings read eff w y := by
  intro w x y hx hy
  refine List.ext_get (by simp [length_readings]) fun i h1 h2 => ?_
  have a : (readings read eff w x).get ⟨i, h1⟩ ≠ true := fun h => hx (h ▸ List.get_mem _ _)
  have b : (readings read eff w y).get ⟨i, h2⟩ ≠ true := fun h => hy (h ▸ List.get_mem _ _)
  exact (Bool.eq_false_iff.2 a).trans (Bool.eq_false_iff.2 b).symm

/-- Some list tells `x` from `y`. -/
theorem apart : ∀ (k : ℕ) (x y : Fin n), x.1 = k → x ≠ y → ∃ v : List ℕ, readings read eff v x ≠ readings read eff v y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hne
    refine ⟨[0], ?_⟩
    have : y.1 ≠ 0 := fun h => hne (Fin.ext (hx.trans h.symm))
    simp [readings, read, hx, this]
  | succ k ih =>
    intro x y hx hne
    obtain ⟨v, hv⟩ := ih (eff (k + 1) x) (eff (k + 1) y) (by
      have := x.2; unfold eff mv; rw [dite_eq_left (by omega)]; simp [hx]) fun h => hne (eff_inj _ h)
    exact ⟨(k + 1) :: v, fun h => hv (List.cons.inj h).2⟩

theorem tells {w : List ℕ} (h : Successor.ListSettles read eff (Set.univ : Set (Fin n)) (Successor.ForGood eff (answers (reply Eq))) w) (x y : Fin n)
    (e : readings read eff w x = readings read eff w y) : x = y := by
  have : Nonempty (Fin n) := ⟨x⟩
  obtain ⟨z, hz⟩ := Successor.listSettles_iff.1 h x trivial []
  have a := hz x trivial rfl; have b := hz y trivial e.symm
  rw [List.append_nil] at a b
  exact after_inj w (a.trans b.symm)
end Row

theorem p6 : Paused.P6 := by
  classical
  intro n hn
  refine ⟨ℕ, Row.read, Row.eff, Row.eff_inj, ?_, fun w hw => ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨w, -, hw⟩ := exists_list (read := Row.read) (eff := Row.eff) (f := (id : Fin n → Fin n)) (F := Finset.univ)
      (fun _ _ _ => Finset.mem_univ _) fun x _ y _ => by
        by_cases e : x = y
        · exact ⟨[], fun _ => e ▸ fun _ => rfl⟩
        · obtain ⟨v, hv⟩ := Row.apart x.1 x y rfl e; exact ⟨v, fun h => (hv h).elim⟩
    refine Successor.win_of_listSettles (Successor.forGood_down (answers_down _)) w _ (Successor.listSettles_iff.2 fun x _ u => ?_)
    refine ⟨after Row.eff (w ++ u) x, fun x' _ h => ?_⟩
    have := hw x' (Finset.mem_univ _) x (Finset.mem_univ _) h u
    rwa [← after_append, ← after_append] at this
  · let T := (Finset.univ : Finset (Fin n)).filter fun x => true ∈ readings Row.read Row.eff w x
    have c := Row.cost w T fun x hx => (Finset.mem_filter.1 hx).2
    have s := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => true ∈ readings Row.read Row.eff w x) (fun x => x.1 + 1)
    have r : ∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ true ∈ readings Row.read Row.eff w x), (x.1 + 1) ≤ n := by
      refine (Finset.sum_le_card_nsmul _ _ n fun x _ => x.2).trans ?_
      have : (Finset.univ.filter (fun x : Fin n => ¬ true ∈ readings Row.read Row.eff w x)).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb => Row.tells hw a b (Row.unseen w a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
      rw [smul_eq_mul]; nlinarith
    have t : ∑ x : Fin n, (x.1 + 1) = n.choose 2 + n := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) n, Finset.sum_add_distrib, Finset.sum_range_id, Nat.choose_two_right]; simp
    simp only [T] at c
    omega
end MT

namespace MT
open Acts

/-! ## P5 is false: a lock for every word of `N` bits, and a wrong act starts the lock again -/
namespace Lock
/-- (the whole word, what is still to be played) -/
abbrev St := List Bool × List Bool
def eff (b : Bool) : St → St
  | (v, []) => (v, [])
  | (v, c :: r) => if b = c then (v, r) else (v, v)
def read (_ : Bool) (_ : St) : Unit := ()
def goal (x : St) : Prop := x.2 = []

theorem opened : ∀ (w v r : List Bool), goal (after eff w (v, r)) → r <+: w ∨ v <:+: w := by
  intro w
  induction w with
  | nil => intro v r h; exact .inl (by rw [show r = [] from h])
  | cons b w ih =>
    intro v r h
    cases r with
    | nil => exact .inl List.nil_prefix
    | cons c r =>
      rw [after_cons] at h
      by_cases e : b = c
      · subst e
        rw [show eff b (v, b :: r) = (v, r) by simp [eff]] at h
        exact (ih v r h).imp (fun k => List.cons_prefix_cons.2 ⟨rfl, k⟩) fun k => k.trans (List.suffix_cons b w).isInfix
      · rw [show eff b (v, c :: r) = (v, v) by simp [eff, e]] at h
        exact .inr (((ih v v h).elim List.IsPrefix.isInfix id).trans (List.suffix_cons b w).isInfix)

theorem lasts : Lasts (exact read eff) (Only goal) := by
  rintro Γ h e o _ ⟨⟨v, r⟩, hx, -, rfl⟩
  obtain rfl : r = [] := h _ hx
  rfl

theorem wins : ∀ (r v : List Bool) (Δ : Set St), Δ ⊆ {(v, r)} → WinIn (exact read eff) Set.univ (Only goal) r.length Δ := by
  intro r
  induction r with
  | nil => intro v Δ h x hx; rw [h hx]; rfl
  | cons c r ih =>
    intro v Δ h
    refine winIn_succ.2 (.inr ⟨c, trivial, exact_open _ _ _ _, fun o => ih v _ ?_⟩)
    rintro _ ⟨x, hx, -, rfl⟩
    rw [h hx]; simp [eff]

theorem safe {N : ℕ} {v : List Bool} (hv : v.length = N) (h : List (Bool × Unit)) :
    WinIn (exact read eff) Set.univ (Only goal) N (state (exact read eff) h {(v, v)}) := by
  let F : Set St := {x | x.1.length ≤ N ∧ x.2.length ≤ N}
  have hF : ∀ e, ∀ x ∈ F, eff e x ∈ F := by
    rintro e ⟨v, _ | ⟨c, r⟩⟩ ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · simp only [eff]
      split_ifs
      · exact ⟨h1, by simp at h2 ⊢; omega⟩
      · exact ⟨h1, h1⟩
  have hm : after eff (h.map Prod.fst) (v, v) ∈ F := after_mem hF _ ⟨hv.le, hv.le⟩
  refine CovIn.mono_left hm.2 (wins _ (after eff (h.map Prod.fst) (v, v)).1 _ fun z hz => ?_)
  obtain ⟨x, hx, -, e⟩ := mem_state.1 hz
  rw [Set.mem_singleton_iff.1 hx] at e
  exact e.symm

/-- All words of `N` bits, as situations. -/
def locks (N : ℕ) : Finset St := Finset.univ.image fun f : Fin N → Bool => (List.ofFn f, List.ofFn f)
theorem card_locks (N : ℕ) : (locks N).card = 2 ^ N := by
  rw [locks, Finset.card_image_of_injective _ fun f g h => List.ofFn_injective (congrArg Prod.fst h)]; simp

theorem long {N : ℕ} {w : List Bool} (h : Settles (exact read eff) (Only goal) w (locks N : Set St)) : 2 ^ N ≤ w.length + 1 := by
  classical
  have sub : (Finset.univ.image fun f : Fin N → Bool => List.ofFn f) ⊆ (Finset.range (w.length + 1)).image fun i => (w.drop i).take N := by
    intro v hv
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨l, hl, hr⟩ := exists_run (read := read) (eff := eff) w (List.ofFn f, List.ofFn f)
    have g := h l hl _ (mem_state.2 ⟨(List.ofFn f, List.ofFn f), by simp [locks], by rw [hl, hr], rfl⟩)
    rw [hl] at g
    obtain ⟨s, t, e⟩ := (opened _ _ _ g).elim List.IsPrefix.isInfix id
    refine Finset.mem_image.2 ⟨s.length, Finset.mem_range.2 ?_, ?_⟩
    · rw [← e]; simp
    · rw [← e, List.append_assoc, List.drop_left]; exact List.take_left' (by simp)
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ List.ofFn_injective] at this
  simpa using this
end Lock

theorem not_p5 : ¬ Paused.P5 := by
  rintro ⟨C, θ, hC, h1, h2, H⟩
  have t0 : 0 ≤ θ / 2 := by linarith
  have t1 : θ / 2 < 1 := by linarith
  have lim := ((tendsto_self_mul_const_pow_of_lt_one t0 t1).const_mul (2 * C)).add ((tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).const_mul (C + 1))
  rw [mul_zero, mul_zero, add_zero] at lim
  obtain ⟨N, hN⟩ := (lim.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨w, hw, hs⟩ := H Lock.St Unit Lock.read Lock.eff (Only Lock.goal) N (Lock.locks N) (only_down _) Lock.lasts (only_empty _) (only_local _)
    fun x hx h => by
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hx
      exact Lock.safe (List.length_ofFn) h
  have a : (2 : ℝ) ^ N ≤ w.length + 1 := by exact_mod_cast Lock.long hs
  rw [Lock.card_locks] at hw
  push_cast at hw
  have p : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have l : Real.log ((2 : ℝ) ^ N + 1) ≤ N + 1 := by
    calc Real.log ((2 : ℝ) ^ N + 1) ≤ Real.log (2 ^ (N + 1)) := Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
      _ = (N + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (N + 1) * 1 := mul_le_mul_of_nonneg_left (by have := Real.log_two_lt_d9; linarith) (by positivity)
      _ = _ := mul_one _
  have q : (1 : ℝ) ≤ θ ^ N := one_le_pow₀ h1
  have b : C * θ ^ N * Real.log ((2 : ℝ) ^ N + 1) ≤ C * θ ^ N * (N + 1) := mul_le_mul_of_nonneg_left l (by positivity)
  have c : (2 : ℝ) ^ N ≤ θ ^ N * (2 * C * N + (C + 1)) := by
    have : (C * N + 1) * 1 ≤ (C * N + 1) * θ ^ N := mul_le_mul_of_nonneg_left q (by positivity)
    nlinarith
  have d : 2 * C * (N * (θ / 2) ^ N) + (C + 1) * (θ / 2) ^ N = θ ^ N * (2 * C * N + (C + 1)) / 2 ^ N := by
    rw [div_pow]; ring
  rw [d, div_lt_one (by positivity)] at hN
  linarith

/-! ## P5 repaired: `2 ^ N` is the right growth, and no further factor `N` is needed -/
section Two
variable {X O : Type} {read : Bool → X → O} {eff : Bool → X → X} {I : Set (Set X)}

/-- The number of acts still needed, if they are chosen best. -/
noncomputable def dist (eff : Bool → X → X) (I : Set (Set X)) (y : X) : ℕ := sInf {k | ∃ v : List Bool, v.length = k ∧ {after eff v y} ∈ I}
/-- The weight of a situation. -/
noncomputable def wt (eff : Bool → X → X) (I : Set (Set X)) (N : ℕ) (y : X) : ℕ := 2 ^ (N + 1) - 2 ^ (N + 1 - dist eff I y)

theorem one_step (hL : Lasts (exact read eff) I) {y : X} (h : {y} ∈ I) (e : Bool) : {eff e y} ∈ I := by
  have := hL _ h e (read e y)
  rwa [show post (exact read eff) e (read e y) {y} = {eff e y} from Set.ext fun z =>
    ⟨fun ⟨_, hx, _, k⟩ => by rw [← k, Set.mem_singleton_iff.1 hx]; rfl, fun hz => ⟨y, rfl, rfl, hz.symm⟩⟩] at this

theorem dist_zero {y : X} (h : {y} ∈ I) : dist eff I y = 0 := Nat.sInf_eq_zero.2 (.inl ⟨[], rfl, h⟩)
theorem wt_zero {N : ℕ} {y : X} (h : {y} ∈ I) : wt eff I N y = 0 := by simp [wt, dist_zero h]

/-- Within reach of the goal, whatever is done. -/
def Near (eff : Bool → X → X) (I : Set (Set X)) (N : ℕ) (y : X) : Prop := ∀ u, ∃ v : List Bool, v.length ≤ N ∧ {after eff v (after eff u y)} ∈ I

theorem Near.dist_le {N : ℕ} {y : X} (h : Near eff I N y) : dist eff I y ≤ N := by
  obtain ⟨v, hv, hg⟩ := h []
  have : dist eff I y ≤ v.length := Nat.sInf_le ⟨v, rfl, hg⟩
  exact this.trans hv
theorem Near.step {N : ℕ} {y : X} (h : Near eff I N y) (e : Bool) : Near eff I N (eff e y) := fun u => h (e :: u)

theorem wt_step {N : ℕ} {y : X} (h : Near eff I N y) (hy : {y} ∉ I) :
    wt eff I N (eff true y) + wt eff I N (eff false y) + 2 ≤ 2 * wt eff I N y := by
  have some : {k | ∃ v : List Bool, v.length = k ∧ {after eff v y} ∈ I}.Nonempty := by
    obtain ⟨v, _, hg⟩ := h []; exact ⟨_, v, rfl, hg⟩
  obtain ⟨v, hv, hg⟩ : ∃ v : List Bool, v.length = dist eff I y ∧ {after eff v y} ∈ I :=
    Nat.sInf_mem some
  have hd := h.dist_le
  have far (e) : wt eff I N (eff e y) + 2 ≤ 2 ^ (N + 1) := by
    have := (h.step e).dist_le
    have a : 2 ^ 1 ≤ 2 ^ (N + 1 - dist eff I (eff e y)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b : 2 ^ (N + 1 - dist eff I (eff e y)) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold wt; omega
  cases v with
  | nil => exact absurd hg hy
  | cons e v =>
    have hv' : dist eff I (eff e y) ≤ v.length := Nat.sInf_le ⟨v, rfl, hg⟩
    rw [List.length_cons] at hv
    have near : wt eff I N (eff e y) + 2 * 2 ^ (N + 1 - dist eff I y) ≤ 2 ^ (N + 1) := by
      have a : 2 ^ (N + 1 - dist eff I y + 1) ≤ 2 ^ (N + 1 - dist eff I (eff e y)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have b : 2 ^ (N + 1 - dist eff I (eff e y)) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at a
      unfold wt; omega
    have f := far (!e)
    have w : wt eff I N y = 2 ^ (N + 1) - 2 ^ (N + 1 - dist eff I y) := rfl
    cases e <;> simp only [Bool.not_true, Bool.not_false] at f <;> omega

open Classical in
/-- The situations not yet at the goal. -/
noncomputable def left (eff : Bool → X → X) (I : Set (Set X)) (Γ : Finset X) (w : List Bool) : Finset X := Γ.filter fun x => {after eff w x} ∉ I

theorem left_mono (hL : Lasts (exact read eff) I) (Γ : Finset X) (w : List Bool) (e : Bool) : (left eff I Γ (w ++ [e])).card ≤ (left eff I Γ w).card := by
  classical
  refine Finset.card_le_card fun x hx => ?_
  have hx := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨hx.1, fun h => hx.2 ?_⟩
  rw [after_append]; exact one_step hL h e

theorem choose_act (hL : Lasts (exact read eff) I) {N : ℕ} {Γ : Finset X} (h : ∀ x ∈ Γ, Near eff I N x) (w : List Bool) :
    ∃ e, ∑ x ∈ Γ, wt eff I N (after eff (w ++ [e]) x) + (left eff I Γ w).card ≤ ∑ x ∈ Γ, wt eff I N (after eff w x) := by
  classical
  have near : ∀ x ∈ Γ, Near eff I N (after eff w x) := fun x hx u => by rw [← after_append]; exact h x hx _
  have key : ∑ x ∈ Γ, (wt eff I N (after eff (w ++ [true]) x) + wt eff I N (after eff (w ++ [false]) x) + if {after eff w x} ∉ I then 2 else 0) ≤
      ∑ x ∈ Γ, 2 * wt eff I N (after eff w x) := Finset.sum_le_sum fun x hx => by
    rw [after_append, after_append]
    change wt eff I N (eff true _) + wt eff I N (eff false _) + _ ≤ _
    split_ifs with g
    · rw [wt_zero (one_step hL g _), wt_zero (one_step hL g _)]; omega
    · exact wt_step (near x hx) g
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at key
  change _ + (left eff I Γ w).card * 2 ≤ _ at key
  by_contra hn
  push Not at hn
  have a := hn true; have b := hn false
  omega

theorem halve (hL : Lasts (exact read eff) I) {N : ℕ} {Γ : Finset X} (h : ∀ x ∈ Γ, Near eff I N x) (w : List Bool) :
    ∃ v : List Bool, v.length = 2 ^ (N + 2) ∧ 2 * (left eff I Γ (w ++ v)).card ≤ (left eff I Γ w).card := by
  classical
  have key : ∀ k, ∃ v : List Bool, v.length = k ∧
      ∑ x ∈ Γ, wt eff I N (after eff (w ++ v) x) + k * (left eff I Γ (w ++ v)).card ≤ ∑ x ∈ Γ, wt eff I N (after eff w x) := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ k ih =>
      obtain ⟨v, hv, hs⟩ := ih
      obtain ⟨e, he⟩ := choose_act hL h (w ++ v)
      have m := left_mono hL Γ (w ++ v) e
      refine ⟨v ++ [e], by simp [hv], ?_⟩
      rw [← List.append_assoc]
      have := Nat.mul_le_mul_left k m
      rw [Nat.succ_mul]; omega
  obtain ⟨v, hv, hs⟩ := key (2 ^ (N + 2))
  refine ⟨v, hv, ?_⟩
  have top : ∑ x ∈ Γ, wt eff I N (after eff w x) ≤ (left eff I Γ w).card * 2 ^ (N + 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const, left, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with g
    · rw [wt_zero g]
    · exact Nat.sub_le _ _
  have hp : 0 < 2 ^ (N + 1) := by positivity
  rw [pow_succ 2 (N + 1)] at hs
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (N + 1)) ?_ hp
  calc _ = 2 ^ (N + 1) * 2 * (left eff I Γ (w ++ v)).card := by ring
    _ ≤ _ := by omega

/-- **P5 with `θ = 2`.**  By `Lock` no smaller `θ` will do. -/
theorem p5_two : ∀ (X O : Type) (read : Bool → X → O) (eff : Bool → X → X)
    (I : Set (Set X)) (N : ℕ) (Γ : Finset X), Down I → Lasts (exact read eff) I → ∅ ∈ I → Local 1 I →
    (∀ x ∈ Γ, ∀ h, WinIn (exact read eff) Set.univ I N (state (exact read eff) h {x})) →
    ∃ w : List Bool, (w.length : ℝ) ≤ 12 * 2 ^ N * Real.log (Γ.card + 1) ∧ Settles (exact read eff) I w (Γ : Set X) := by
  classical
  intro X O read eff I N Γ hI hL h0 hloc H
  obtain rfl | hne := Γ.eq_empty_or_nonempty
  · exact ⟨[], by simp, fun h _ => hL.state h (by simpa using h0)⟩
  have near : ∀ x ∈ Γ, Near eff I N x := fun x hx u => by
    obtain ⟨l, hl, hr⟩ := exists_run (read := read) (eff := eff) u x
    have k := H x hx l
    rw [state_eq_image (by rintro _ rfl; rw [hl, hr]), hl, Set.image_singleton] at k
    obtain ⟨v, hv, hd⟩ := dealt_of_winIn h0 k
    have := hd (by rintro _ rfl _ rfl; rfl)
    rw [Set.image_singleton] at this
    exact ⟨v, hv, this⟩
  have key : ∀ j, ∃ w : List Bool, w.length = j * 2 ^ (N + 2) ∧ 2 ^ j * (left eff I Γ w).card ≤ Γ.card := by
    intro j
    induction j with
    | zero => exact ⟨[], by simp, by rw [pow_zero, one_mul]; exact Finset.card_filter_le _ _⟩
    | succ j ih =>
      obtain ⟨w, hw, hc⟩ := ih
      obtain ⟨v, hv, h2⟩ := halve hL near w
      refine ⟨w ++ v, by rw [List.length_append, hw, hv]; ring, ?_⟩
      calc 2 ^ (j + 1) * (left eff I Γ (w ++ v)).card = 2 ^ j * (2 * (left eff I Γ (w ++ v)).card) := by ring
        _ ≤ 2 ^ j * (left eff I Γ w).card := Nat.mul_le_mul_left _ h2
        _ ≤ _ := hc
  obtain ⟨w, hw, hc⟩ := key (Nat.log 2 Γ.card + 1)
  have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) Γ.card
  have z : (left eff I Γ w).card = 0 := by
    by_contra hz
    have := Nat.mul_le_mul_left (2 ^ (Nat.log 2 Γ.card + 1)) (Nat.one_le_iff_ne_zero.2 hz)
    omega
  refine ⟨w, ?_, settles_of_dealt hloc fun P hP hk => ?_⟩
  · have c1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hne.card_pos
    have l2 := Real.log_two_gt_d9
    have a : (Nat.log 2 Γ.card : ℝ) * Real.log 2 ≤ Real.log (Γ.card + 1) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      have : (2 ^ Nat.log 2 Γ.card : ℕ) ≤ Γ.card := Nat.pow_log_le_self 2 hne.card_pos.ne'
      have : ((2 : ℝ) ^ Nat.log 2 Γ.card) ≤ Γ.card := by exact_mod_cast this
      linarith
    have b : Real.log 2 ≤ Real.log (Γ.card + 1) := Real.log_le_log (by norm_num) (by linarith)
    have n0 : (0 : ℝ) ≤ Nat.log 2 Γ.card := by positivity
    have c : (Nat.log 2 Γ.card : ℝ) + 1 ≤ 3 * Real.log (Γ.card + 1) := by nlinarith
    rw [hw]; push_cast
    calc ((Nat.log 2 Γ.card : ℝ) + 1) * 2 ^ (N + 2) ≤ (3 * Real.log (Γ.card + 1)) * 2 ^ (N + 2) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by rw [pow_add]; ring
  · intro _
    obtain rfl | ⟨x, hx⟩ := P.eq_empty_or_nonempty
    · simpa using h0
    obtain rfl : P = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => Finset.card_le_one.1 hk y hy x hx⟩
    rw [Finset.coe_singleton, Set.image_singleton]
    by_contra g
    exact absurd (Finset.card_eq_zero.1 z) (Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨hP (by simp), g⟩))
end Two
end MT

example : Paused.P1 ∧ Paused.P2 ∧ ¬ Paused.P3 ∧ Paused.P4 ∧ ¬ Paused.P5 ∧ Paused.P6 :=
  ⟨MT.p1, MT.p2, MT.not_p3, MT.p4, MT.not_p5, MT.p6⟩
#print axioms MT.p1
#print axioms MT.p2
#print axioms MT.not_p3
#print axioms MT.p3_finite
#print axioms MT.p4
#print axioms MT.p6
#print axioms MT.not_p5
#print axioms MT.p5_two
