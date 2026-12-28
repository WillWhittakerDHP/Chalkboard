import CascadeMemory.Withdrawal.Records.CorrectionGrowth

/-!
# When the number of correction tables is unbounded

Over finitely many states the number of correction tables is unbounded in the length exactly when some history has two
loops `u` and `v` of one length, `u` before `y` and `v` after it, that change neither the state before a later step nor
the answers after an earlier one, and `x ++ u ++ y ++ z` and `x ++ y ++ v ++ z` have different tables
(`correctionTables_unbounded_iff`).  Otherwise the table of a long history is periodic away from its ends
(`middle_periodic`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

section Words

variable {α : Type}

private def rep (m : ℕ) (u : List α) : List α := (List.replicate m u).flatten

private theorem rep_zero (u : List α) : rep 0 u = [] := rfl

private theorem rep_succ (m : ℕ) (u : List α) : rep (m + 1) u = u ++ rep m u := by
  simp [rep, List.replicate_succ]

private theorem rep_one (u : List α) : rep 1 u = u := by simp [rep]

private theorem length_rep (m : ℕ) (u : List α) : (rep m u).length = m * u.length := by
  simp [rep]

private theorem mem_rep {m : ℕ} {u : List α} {f : α} (h : f ∈ rep m u) : f ∈ u := by
  simp only [rep, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨_, rfl⟩, h⟩ := h
  exact h

private theorem getElem?_rep (u : List α) (m t : ℕ) (h : t < m * u.length) :
    (rep m u)[t]? = u[t % u.length]? := by
  induction m generalizing t with
  | zero => simp at h
  | succ m ih =>
    rw [rep_succ, List.getElem?_append]
    split_ifs with ht
    · rw [Nat.mod_eq_of_lt ht]
    · have h1 : u.length ≤ t := by omega
      rw [Nat.succ_mul] at h
      rw [ih (t - u.length) (by omega), ← Nat.mod_eq_sub_mod h1]

private theorem periodic {U Y W : List α} {d : ℕ} (hd : 0 < d) (hU : 0 < U.length)
    (e : rep d U ++ Y = Y ++ W) (t : ℕ) (ht : t < Y.length + d * U.length) :
    (Y ++ W)[t]? = U[t % U.length]? := by
  have hp : 0 < d * U.length := Nat.mul_pos hd hU
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [← e, List.getElem?_append, length_rep]
    split_ifs with h
    · exact getElem?_rep _ _ _ h
    · have h2 := ih (t - d * U.length) (by omega) (by omega)
      rw [List.getElem?_append_left (by omega)] at h2
      rw [h2]
      have h3 : t % U.length = (t - d * U.length) % U.length := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_lt h), Nat.add_mul_mod_self_right]
      rw [h3]

private theorem swap_of_rep {U Y V : List α} {d : ℕ} (hd : 0 < d) (hl : U.length = V.length)
    (e : rep d U ++ Y = Y ++ rep d V) : U ++ Y = Y ++ V := by
  rcases Nat.eq_zero_or_pos U.length with h0 | hU
  · rw [List.length_eq_zero_iff.1 h0, List.length_eq_zero_iff.1 (hl.symm.trans h0)]; simp
  have hp := periodic hd hU e
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hle : U.length ≤ (d + 1) * U.length := Nat.le_mul_of_pos_left _ (by omega)
  refine List.ext_getElem? fun t => ?_
  by_cases ht : t < Y.length + U.length
  · have h1 : (Y ++ V)[t]? = U[t % U.length]? := by
      rw [← hp t (by omega), rep_succ, ← List.append_assoc, List.getElem?_append_left (l₁ := Y ++ V)]
      simp; omega
    rw [h1, List.getElem?_append]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · have h2 := hp (t - U.length) (by omega)
      rw [List.getElem?_append_left (by omega)] at h2
      rw [h2, ← Nat.mod_eq_sub_mod (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end Words

variable {Q A : Type} {ops : Set (Q → Q)} {g : Q → A} {q : Q}

private theorem run_rep {u : List (Q → Q)} {s : Q} (h : run u s = s) (m : ℕ) : run (rep m u) s = s := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep_succ, run_append, h, ih]

private theorem comp_run_append (G : Q → A) (a b : List (Q → Q)) : G ∘ run (a ++ b) = (G ∘ run b) ∘ run a := by
  funext s; simp [run_append]

private theorem comp_rep {u : List (Q → Q)} {G : Q → A} (h : G ∘ run u = G) (m : ℕ) : G ∘ run (rep m u) = G := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep_succ, comp_run_append, ih, h]

private theorem table_rep {u : List (Q → Q)} {G : Q → A} {s : Q} (h : run u s = s) (h' : G ∘ run u = G) (m : ℕ) :
    correctionTable ops G s (rep m u) = rep m (correctionTable ops G s u) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep_succ, rep_succ, correctionTable_append, comp_rep h', h, ih]

private theorem length_table (G : Q → A) (s : Q) (h : List (Q → Q)) : (correctionTable ops G s h).length = h.length := by
  simp [correctionTable]

private theorem table_loops {x u y v z : List (Q → Q)} (hu : run u (run x q) = run x q)
    (hv : run v (run y (run x q)) = run y (run x q))
    (hu' : ((g ∘ run z) ∘ run y) ∘ run u = (g ∘ run z) ∘ run y) (hv' : (g ∘ run z) ∘ run v = g ∘ run z) (i j : ℕ) :
    correctionTable ops g q (x ++ (rep i u ++ (y ++ (rep j v ++ z)))) =
      correctionTable ops ((g ∘ run z) ∘ run y) q x ++
        (rep i (correctionTable ops ((g ∘ run z) ∘ run y) (run x q) u) ++
          (correctionTable ops (g ∘ run z) (run x q) y ++
            (rep j (correctionTable ops (g ∘ run z) (run y (run x q)) v) ++
              correctionTable ops g (run y (run x q)) z))) := by
  simp only [correctionTable_append, comp_run_append, comp_rep hv', comp_rep hu', run_rep hu, run_rep hv,
    table_rep hu hu', table_rep hv hv']

private theorem unbounded_of_loops [Finite Q] {x u y v z : List (Q → Q)} (ho : ∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops)
    (hl : u.length = v.length) (hu : run u (run x q) = run x q)
    (hv : run v (run y (run x q)) = run y (run x q))
    (hu' : ((g ∘ run z) ∘ run y) ∘ run u = (g ∘ run z) ∘ run y) (hv' : (g ∘ run z) ∘ run v = g ∘ run z)
    (hne : correctionTable ops g q (x ++ u ++ y ++ z) ≠ correctionTable ops g q (x ++ y ++ v ++ z)) (m : ℕ) :
    m < (correctionTable ops g q '' {h | h.length = x.length + m * u.length + y.length + z.length ∧
      ∀ f ∈ h, f ∈ ops}).ncard := by
  have T := table_loops (ops := ops) hu hv hu' hv'
  let w (i : ℕ) := x ++ (rep i u ++ (y ++ (rep (m - i) v ++ z)))
  have hfin : (correctionTable ops g q '' {h | h.length = x.length + m * u.length + y.length + z.length ∧
      ∀ f ∈ h, f ∈ ops}).Finite :=
    ((List.finite_length_eq (Q → Q) _).subset (by rintro h ⟨h1, _⟩; exact h1)).image _
  have hinj : Set.InjOn (fun i => correctionTable ops g q (w i)) (Set.Iic m) := by
    have key : ∀ i j, i < j → j ≤ m → correctionTable ops g q (w i) ≠ correctionTable ops g q (w j) := by
      intro i j hij hj e
      simp only [w, T] at e
      have e := List.append_cancel_left e
      obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      have radd {β : Type} (a b : ℕ) (l : List β) : rep (a + b) l = rep a l ++ rep b l := by
        simp only [rep, List.replicate_add, List.flatten_append]
      rw [radd i d, show m - i = d + (m - (i + d)) by omega, radd d] at e
      simp only [List.append_assoc] at e
      have e := List.append_cancel_left e
      simp only [← List.append_assoc] at e
      have e := List.append_cancel_right (List.append_cancel_right e)
      have e := swap_of_rep (by omega) (by simp only [length_table, hl]) e.symm
      apply hne
      have t1 := T 1 0
      have t2 := T 0 1
      simp only [rep_one, rep_zero, List.nil_append] at t1 t2
      simp only [List.append_assoc] at t1 t2 e ⊢
      rw [t1, t2]
      simp only [← List.append_assoc] at e ⊢
      simp only [List.append_assoc _ _ (correctionTable ops (g ∘ run z) _ y),
        List.append_assoc _ _ (correctionTable ops (g ∘ run z) _ v), e]
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact (key i j h hj e).elim
    · exact h
    · exact (key j i h hi e.symm).elim
  have hsub : (fun i => correctionTable ops g q (w i)) '' Set.Iic m ⊆ correctionTable ops g q ''
      {h | h.length = x.length + m * u.length + y.length + z.length ∧ ∀ f ∈ h, f ∈ ops} := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨w i, ⟨?_, ?_⟩, rfl⟩
    · have : i * u.length + (m - i) * u.length = m * u.length := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hi]
      simp only [w, List.length_append, length_rep, ← hl]
      omega
    · intro f hf
      apply ho
      simp only [w, List.mem_append] at hf ⊢
      rcases hf with h | h | h | h | h
      · simp [h]
      · simp [mem_rep h]
      · simp [h]
      · simp [mem_rep h]
      · simp [h]
  have := Set.ncard_le_ncard hsub hfin
  rw [hinj.ncard_image, Set.ncard_eq_toFinset_card'] at this
  simp at this
  omega

private theorem getElem?_table (h : List (Q → Q)) (t : ℕ) (ht : t < h.length) :
    (correctionTable ops g q h)[t]? =
      some fun r => (g ∘ run (h.drop (t + 1))) (r.1 (run (h.take t) q)) := by
  simp [correctionTable, ht, run_set]

private theorem pigeon {C : Type} [Finite C] (τ : ℕ → C) : ∃ i j, i < j ∧ j ≤ Nat.card C ∧ τ i = τ j := by
  have := Fintype.ofFinite C
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Nat.card C + 1) => τ i) (by simp)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, e⟩
  · exact ⟨j, i, h, by omega, e.symm⟩

private abbrev Code (g : Q → A) := Q × Set.range fun p : Q → Q => g ∘ p

private theorem middle_periodic [Finite Q]
    (H : ∀ x u y v z : List (Q → Q), (∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops) → u.length = v.length →
      run u (run x q) = run x q → run v (run y (run x q)) = run y (run x q) →
      ((g ∘ run z) ∘ run y) ∘ run u = (g ∘ run z) ∘ run y → (g ∘ run z) ∘ run v = g ∘ run z →
      correctionTable ops g q (x ++ u ++ y ++ z) = correctionTable ops g q (x ++ y ++ v ++ z))
    (h : List (Q → Q)) (ho : ∀ f ∈ h, f ∈ ops) (hn : 2 * Nat.card (Code g) ≤ h.length) :
    ∃ a, 0 < a ∧ a ≤ Nat.card (Code g) ∧ ∀ t, Nat.card (Code g) ≤ t → t < h.length - Nat.card (Code g) →
      (correctionTable ops g q h)[t]? = (correctionTable ops g q h)[t - a]? := by
  set K := Nat.card (Code g)
  let σ (t : ℕ) : Code g := (run (h.take t) q, ⟨g ∘ run (h.drop t), _, rfl⟩)
  obtain ⟨i, j, hij, hj, e⟩ := pigeon σ
  obtain ⟨k', l', hkl', hl', e'⟩ := pigeon fun t => σ (h.length - K + t)
  obtain ⟨k, hk⟩ : ∃ k, k = h.length - K + k' := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = h.length - K + l' := ⟨_, rfl⟩
  simp only [← hk, ← hl] at e'
  change j ≤ K at hj
  change l' ≤ K at hl'
  have hkl : k < l := by omega
  have hln : l ≤ h.length := by omega
  have hil : i ≤ l := by omega
  have e1 : run (h.take i) q = run (h.take j) q := congrArg Prod.fst e
  have e2 : g ∘ run (h.drop i) = g ∘ run (h.drop j) := congrArg (fun c : Code g => c.2.1) e
  have e1' : run (h.take k) q = run (h.take l) q := congrArg Prod.fst e'
  have e2' : g ∘ run (h.drop k) = g ∘ run (h.drop l) := congrArg (fun c : Code g => c.2.1) e'
  clear e e'
  have tk {a b : ℕ} (hab : a ≤ b) : h.take b = h.take a ++ (h.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' hab]
  have dr {a b : ℕ} (hab : a ≤ b) : h.drop a = (h.drop a).take (b - a) ++ h.drop b := by
    conv_lhs => rw [← List.take_append_drop (b - a) (h.drop a), List.drop_drop, Nat.add_sub_cancel' hab]
  set x := h.take i
  set u := (h.drop i).take (j - i)
  set y := (h.drop i).take (l - i)
  set v := (h.drop k).take (l - k)
  set z := h.drop l
  have lu : u.length = j - i := by simp [u]; omega
  have lv : v.length = l - k := by simp [v]; omega
  have ly : y.length = l - i := by simp [y]; omega
  have lx : x.length = i := by simp [x]; omega
  have hxyz : h = x ++ (y ++ z) := by rw [← dr hil]; exact (List.take_append_drop i h).symm
  have hu : run u (run x q) = run x q := by rw [← run_append, ← tk hij.le]; exact e1.symm
  have hxy : run y (run x q) = run (h.take l) q := by rw [← run_append, ← tk hil]
  have hv : run v (run y (run x q)) = run y (run x q) := by
    rw [hxy, ← e1', ← run_append, ← tk hkl.le]; exact e1'.symm
  have hu' : ((g ∘ run z) ∘ run y) ∘ run u = (g ∘ run z) ∘ run y := by
    have hyz : (g ∘ run z) ∘ run y = g ∘ run (h.drop i) := by rw [← comp_run_append, ← dr hil]
    rw [hyz, e2, ← comp_run_append, ← dr hij.le]; exact e2
  have hv' : (g ∘ run z) ∘ run v = g ∘ run z := by
    rw [← comp_run_append, ← dr hkl.le]; exact e2'
  have T := table_loops (ops := ops) hu hv hu' hv'
  have mem : ∀ f, f ∈ x ∨ f ∈ u ∨ f ∈ y ∨ f ∈ v ∨ f ∈ z → f ∈ ops := by
    rintro f (hf | hf | hf | hf | hf)
    · exact ho f (List.mem_of_mem_take hf)
    · exact ho f (List.mem_of_mem_drop (List.mem_of_mem_take hf))
    · exact ho f (List.mem_of_mem_drop (List.mem_of_mem_take hf))
    · exact ho f (List.mem_of_mem_drop (List.mem_of_mem_take hf))
    · exact ho f (List.mem_of_mem_drop hf)
  have E := H x (rep (l - k) u) y (rep (j - i) v) z (by
      intro f hf
      apply mem
      simp only [List.mem_append] at hf
      rcases hf with (((hf | hf) | hf) | hf) | hf
      · exact .inl hf
      · exact .inr (.inl (mem_rep hf))
      · exact .inr (.inr (.inl hf))
      · exact .inr (.inr (.inr (.inl (mem_rep hf))))
      · exact .inr (.inr (.inr (.inr hf))))
    (by rw [length_rep, length_rep, lu, lv, Nat.mul_comm]) (run_rep hu _) (run_rep hv _) (comp_rep hu' _)
    (comp_rep hv' _)
  have t1 := T (l - k) 0
  have t2 := T 0 (j - i)
  have t0 := T 0 0
  simp only [rep_zero, List.nil_append] at t0 t1 t2
  simp only [List.append_assoc] at E
  rw [t1, t2] at E
  have E := List.append_cancel_left E
  simp only [← List.append_assoc] at E
  have E := List.append_cancel_right E
  set U := correctionTable ops ((g ∘ run z) ∘ run y) (run x q) u
  set Y := correctionTable ops (g ∘ run z) (run x q) y
  have lU : U.length = j - i := by rw [length_table, lu]
  have lY : Y.length = l - i := by rw [length_table, ly]
  have P := periodic (by omega) (by omega) E
  have get (t : ℕ) (h1 : i ≤ t) (h2 : t < l) : (correctionTable ops g q h)[t]? = U[(t - i) % (j - i)]? := by
    conv_lhs => rw [hxyz]
    rw [t0, List.getElem?_append_right (by rw [length_table, lx]; exact h1), length_table, lx,
      List.getElem?_append_left (by omega), ← lU, ← P (t - i) (by omega), List.getElem?_append_left (by omega)]
  refine ⟨j - i, by omega, by omega, fun t h1 h2 => ?_⟩
  rw [get t (by omega) (by omega), get (t - (j - i)) (by omega) (by omega),
    Nat.mod_eq_sub_mod (show j - i ≤ t - i by omega), show t - i - (j - i) = t - (j - i) - i by omega]

theorem correctionTables_unbounded_iff :
    ∀ (Q A : Type) [Finite Q] (ops : Set (Q → Q)) (g : Q → A) (q : Q),
      (¬ ∃ b, ∀ n, (correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard ≤ b) ↔
        ∃ x u y v z : List (Q → Q), (∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops) ∧ u.length = v.length ∧
          run (x ++ u) q = run x q ∧ run (x ++ y ++ v) q = run (x ++ y) q ∧
          g ∘ run (u ++ y ++ z) = g ∘ run (y ++ z) ∧ g ∘ run (v ++ z) = g ∘ run z ∧
          correctionTable ops g q (x ++ u ++ y ++ z) ≠ correctionTable ops g q (x ++ y ++ v ++ z) := by
  intro Q A _ ops g q
  constructor
  · intro hb
    by_contra H
    apply hb
    have H' : ∀ x u y v z : List (Q → Q), (∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops) → u.length = v.length →
        run u (run x q) = run x q → run v (run y (run x q)) = run y (run x q) →
        ((g ∘ run z) ∘ run y) ∘ run u = (g ∘ run z) ∘ run y → (g ∘ run z) ∘ run v = g ∘ run z →
        correctionTable ops g q (x ++ u ++ y ++ z) = correctionTable ops g q (x ++ y ++ v ++ z) := by
      intro x u y v z h1 h2 h3 h4 h5 h6
      by_contra hne
      refine H ⟨x, u, y, v, z, h1, h2, ?_, ?_, ?_, ?_, hne⟩
      · rw [run_append, h3]
      · rw [run_append, run_append, h4]
      · rw [List.append_assoc, comp_run_append, comp_run_append, h5]
      · rw [comp_run_append, h6]
    set K := Nat.card (Code g) with hK
    refine ⟨Nat.card (Fin (K + 1) × (Fin (2 * K) → Code g)), fun n => ?_⟩
    let c (h : List (Q → Q)) (t : ℕ) : Code g := (run (h.take t) q, ⟨g ∘ run (h.drop (t + 1)), _, rfl⟩)
    have hc (h h' : List (Q → Q)) (t : ℕ) (ht : t < h.length) (ht' : t < h'.length) (e : c h t = c h' t) :
        (correctionTable ops g q h)[t]? = (correctionTable ops g q h')[t]? := by
      have e1 : run (h.take t) q = run (h'.take t) q := congrArg Prod.fst e
      have e2 : g ∘ run (h.drop (t + 1)) = g ∘ run (h'.drop (t + 1)) := congrArg (fun c : Code g => c.2.1) e
      rw [getElem?_table h t ht, getElem?_table h' t ht', e1, e2]
    have hP (s : correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}) :
        ∃ h : List (Q → Q), ∃ a : Fin (K + 1), h.length = n ∧ correctionTable ops g q h = s ∧
          (2 * K ≤ n → 0 < a.1 ∧ ∀ t, K ≤ t → t < n - K →
            (correctionTable ops g q h)[t]? = (correctionTable ops g q h)[t - a.1]?) := by
      obtain ⟨_, h, ⟨hl, ho⟩, rfl⟩ := s
      by_cases hn : 2 * K ≤ n
      · obtain ⟨a, h0, h1, h2⟩ := middle_periodic H' h ho (by rw [hl]; exact hn)
        exact ⟨h, ⟨a, by omega⟩, hl, rfl, fun _ => ⟨h0, by rw [hl] at h2; exact h2⟩⟩
      · exact ⟨h, 0, hl, rfl, fun h => (hn h).elim⟩
    choose w a hw hs ha using hP
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective
      (fun s => (a s, fun i : Fin (2 * K) => if i.1 < K then c (w s) i else c (w s) (n - 2 * K + i))) ?_
    intro s s' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨ea, ec⟩ := e
    apply Subtype.ext
    rw [← hs s, ← hs s']
    refine List.ext_getElem? fun t => ?_
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < n
      swap
      · rw [List.getElem?_eq_none (by rw [length_table, hw]; omega),
          List.getElem?_eq_none (by rw [length_table, hw]; omega)]
      by_cases h1 : t < K
      · have := congrFun ec ⟨t, by omega⟩
        simp only [h1, if_true] at this
        exact hc _ _ t (by rw [hw]; exact ht) (by rw [hw]; exact ht) this
      by_cases h2 : 2 * K ≤ n ∧ t < n - K
      · obtain ⟨p0, p1⟩ := ha s h2.1
        obtain ⟨_, p2⟩ := ha s' h2.1
        rw [p1 t (by omega) h2.2, p2 t (by omega) h2.2, ← ea]
        exact ih _ (by omega)
      · have := congrFun ec ⟨t - (n - 2 * K), by omega⟩
        have h3 : ¬ t - (n - 2 * K) < K := by omega
        simp only [h3, if_false, show n - 2 * K + (t - (n - 2 * K)) = t by omega] at this
        exact hc _ _ t (by rw [hw]; exact ht) (by rw [hw]; exact ht) this
  · rintro ⟨x, u, y, v, z, ho, hl, hu, hv, hu', hv', hne⟩ ⟨b, hb⟩
    simp only [run_append] at hu hv
    rw [List.append_assoc, comp_run_append, comp_run_append] at hu'
    rw [comp_run_append] at hv'
    exact absurd (hb _) (not_le.2 (unbounded_of_loops ho hl hu hv hu' hv' hne b))

end Cascade.Withdrawal.Revision
