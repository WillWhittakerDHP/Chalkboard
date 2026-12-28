import CascadeMemory.Withdrawal.Records.CorrectionGrowth

/-!
# When the number of correction tables is unbounded

`correctionTables_unbounded` settles `correctionTables_unbounded_iff`: over finitely many states the number of
correction tables is unbounded in the length exactly when some history has two loops of one length, `u` before `y` and
`v` after it, whose tables satisfy `U ++ Y ≠ Y ++ V`.  If there are none, a long history's table between its first and
last repeated configurations is a prefix of a periodic list fixed by the first of these, so a table is determined by
its length and boundedly many choices.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

variable {Q A : Type}

section Words

variable {α : Type}

private def rep (k : ℕ) (l : List α) : List α := (List.replicate k l).flatten

private theorem rep_zero (l : List α) : rep 0 l = [] := rfl

private theorem rep_succ (k : ℕ) (l : List α) : rep (k + 1) l = l ++ rep k l := by
  simp [rep, List.replicate_succ]

private theorem rep_add (a b : ℕ) (l : List α) : rep (a + b) l = rep a l ++ rep b l := by
  rw [rep, List.replicate_add, List.flatten_append]; rfl

private theorem rep_one (l : List α) : rep 1 l = l := by simp [rep]

private theorem length_rep (k : ℕ) (l : List α) : (rep k l).length = k * l.length := by
  simp [rep]

private theorem rep_mul (a b : ℕ) (l : List α) : rep a (rep b l) = rep (a * b) l := by
  induction a with
  | zero => simp [rep_zero]
  | succ a ih => rw [rep_succ, ih, ← rep_add]; congr 1; ring

private theorem mem_rep {k : ℕ} {l : List α} {f : α} (h : f ∈ rep k l) : f ∈ l := by
  simp only [rep, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨_, ⟨-, rfl⟩, h⟩ := h
  exact h

private theorem root {U V : List α} (hl : U.length = V.length) (k : ℕ) (Y : List α)
    (h : rep (k + 1) U ++ Y = Y ++ rep (k + 1) V) : U ++ Y = Y ++ V := by
  induction hn : Y.length using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
    subst hn
    obtain h0 | h0 := Nat.eq_zero_or_pos U.length
    · rw [List.length_eq_zero_iff.1 h0, List.length_eq_zero_iff.1 (hl.symm.trans h0)]; simp
    obtain hY | hY := le_total U.length Y.length
    · obtain ⟨Y', rfl⟩ : U <+: Y := by
        refine List.prefix_of_prefix_length_le (l₃ := rep (k + 1) U ++ Y) ?_ ?_ hY
        · rw [rep_succ, List.append_assoc]; exact List.prefix_append ..
        · rw [h]; exact List.prefix_append ..
      have h' : rep (k + 1) U ++ Y' = Y' ++ rep (k + 1) V := by
        have e : rep (k + 1) U ++ U = U ++ rep (k + 1) U := by
          rw [← rep_succ, rep_add (k + 1) 1, rep_one]
        rw [← List.append_assoc, e, List.append_assoc, List.append_assoc] at h
        exact List.append_cancel_left h
      have := ih Y'.length (by simp; omega) Y' h' rfl
      rw [List.append_assoc, ← this]
    · obtain ⟨R, rfl⟩ : Y <+: U := by
        refine List.prefix_of_prefix_length_le (l₃ := rep (k + 1) U ++ Y) ?_ ?_ hY
        · rw [h]; exact List.prefix_append ..
        · rw [rep_succ, List.append_assoc]; exact List.prefix_append ..
      have e : (Y ++ R) ++ (rep k (Y ++ R) ++ Y) = Y ++ (V ++ rep k V) := by
        rw [← List.append_assoc, ← rep_succ, h, rep_succ]
      rw [List.append_assoc] at e
      have e := List.append_cancel_left e
      have hc : rep k (Y ++ R) ++ Y = Y ++ rep k (R ++ Y) := by
        clear * -
        induction k with
        | zero => simp [rep_zero]
        | succ k ih => rw [rep_succ, rep_succ, List.append_assoc, ih]; simp
      rw [hc, ← List.append_assoc] at e
      rw [List.append_assoc, (List.append_inj e (by simp at hl ⊢; omega)).1]

private theorem eq_take {W Y V : List α} (hW : W ≠ []) (k : ℕ) (h : rep (k + 1) W ++ Y = Y ++ V) :
    Y = (rep Y.length W).take Y.length := by
  have hp (m : ℕ) : rep m (rep (k + 1) W) ++ Y = Y ++ rep m V := by
    induction m with
    | zero => simp [rep_zero]
    | succ m ih => rw [rep_succ, List.append_assoc, ih, ← List.append_assoc, h, List.append_assoc, ← rep_succ]
  have h1 : 1 ≤ W.length := List.length_pos_iff.2 hW
  have h2 := hp Y.length
  rw [rep_mul, show Y.length * (k + 1) = Y.length + Y.length * k by ring, rep_add, List.append_assoc] at h2
  have h3 := congrArg (List.take Y.length) h2
  rw [List.take_left' rfl, List.take_append_of_le_length (by rw [length_rep]; exact Nat.le_mul_of_pos_right _ h1)] at h3
  exact h3.symm

end Words

variable {ops : Set (Q → Q)} {g : Q → A} {q : Q}

private theorem run_append' (a b : List (Q → Q)) : run (a ++ b) = run b ∘ run a := funext (run_append a b)

private theorem length_table (φ : Q → A) (s : Q) (h : List (Q → Q)) : (correctionTable ops φ s h).length = h.length := by
  simp [correctionTable]

private theorem loop_rep {u : List (Q → Q)} {s : Q} {φ : Q → A} (hs : run u s = s) (hφ : φ ∘ run u = φ) (k : ℕ) :
    run (rep k u) s = s ∧ φ ∘ run (rep k u) = φ ∧
      correctionTable ops φ s (rep k u) = rep k (correctionTable ops φ s u) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by rw [rep_succ, run_append, hs, h1], ?_, ?_⟩
    · rw [rep_succ, run_append', ← Function.comp_assoc, h2, hφ]
    · rw [rep_succ, correctionTable_append, h2, hs, h3, rep_succ]

private theorem table_loops {x u y v z : List (Q → Q)} (hu : run u (run x q) = run x q)
    (hv : run v (run y (run x q)) = run y (run x q)) (hu' : (g ∘ run (y ++ z)) ∘ run u = g ∘ run (y ++ z))
    (hv' : (g ∘ run z) ∘ run v = g ∘ run z) :
    correctionTable ops g q (x ++ (u ++ (y ++ (v ++ z)))) =
      correctionTable ops (g ∘ run (y ++ z)) q x ++ (correctionTable ops (g ∘ run (y ++ z)) (run x q) u ++
        (correctionTable ops (g ∘ run z) (run x q) y ++ (correctionTable ops (g ∘ run z) (run y (run x q)) v ++
          correctionTable ops g (run y (run x q)) z))) := by
  have e1 : g ∘ run (v ++ z) = g ∘ run z := by rw [run_append', ← Function.comp_assoc, hv']
  have e2 : g ∘ run (y ++ (v ++ z)) = g ∘ run (y ++ z) := by
    rw [run_append', ← Function.comp_assoc, e1, Function.comp_assoc, ← run_append']
  have e3 : g ∘ run (u ++ (y ++ (v ++ z))) = g ∘ run (y ++ z) := by
    rw [run_append', ← Function.comp_assoc, e2, hu']
  simp only [correctionTable_append, e1, e2, e3, hu, hv]

/-- The right side of `correctionTables_unbounded_iff`. -/
private def Cross (ops : Set (Q → Q)) (g : Q → A) (q : Q) : Prop :=
  ∃ x u y v z : List (Q → Q), (∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops) ∧ u.length = v.length ∧
    run (x ++ u) q = run x q ∧ run (x ++ y ++ v) q = run (x ++ y) q ∧
    g ∘ run (u ++ y ++ z) = g ∘ run (y ++ z) ∧ g ∘ run (v ++ z) = g ∘ run z ∧
    correctionTable ops g q (x ++ u ++ y ++ z) ≠ correctionTable ops g q (x ++ y ++ v ++ z)

private theorem cross_iff : Cross ops g q ↔ ∃ x u y v z : List (Q → Q), (∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops) ∧
    u.length = v.length ∧ run u (run x q) = run x q ∧ run v (run y (run x q)) = run y (run x q) ∧
    (g ∘ run (y ++ z)) ∘ run u = g ∘ run (y ++ z) ∧ (g ∘ run z) ∘ run v = g ∘ run z ∧
    correctionTable ops (g ∘ run (y ++ z)) (run x q) u ++ correctionTable ops (g ∘ run z) (run x q) y ≠
      correctionTable ops (g ∘ run z) (run x q) y ++ correctionTable ops (g ∘ run z) (run y (run x q)) v := by
  refine exists_congr fun x => exists_congr fun u => exists_congr fun y => exists_congr fun v => exists_congr fun z =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [run_append x u, run_append (x ++ y) v, run_append x y, List.append_assoc u, run_append' u, run_append' v,
    ← Function.comp_assoc, ← Function.comp_assoc]
  refine and_congr_right fun hu => and_congr_right fun hv => and_congr_right fun hu' => and_congr_right fun hv' =>
    not_congr ?_
  have t1 := table_loops (ops := ops) (g := g) (y := y) (v := []) (z := z) hu rfl hu' rfl
  have t2 := table_loops (ops := ops) (g := g) (u := []) (x := x) (y := y) (z := z) rfl hv rfl hv'
  simp only [List.nil_append, show ∀ (φ : Q → A) s, correctionTable ops φ s [] = [] from fun _ _ => rfl] at t1 t2
  rw [show x ++ u ++ y ++ z = x ++ (u ++ (y ++ z)) by simp, show x ++ y ++ v ++ z = x ++ (y ++ (v ++ z)) by simp, t1, t2]
  constructor
  · intro e
    have e := List.append_cancel_left e
    rw [← List.append_assoc, ← List.append_assoc] at e
    exact List.append_cancel_right e
  · intro e
    rw [← List.append_assoc (correctionTable ops _ _ u), e, List.append_assoc]

private theorem finite_tables' [Finite Q] (n : ℕ) :
    (correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).Finite :=
  ((List.finite_length_eq (Q → Q) n).subset (t := {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}) fun _ h => h.1).image _

private theorem unbounded_of_cross [Finite Q] (h : Cross ops g q) (b : ℕ) :
    ∃ n, b < (correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard := by
  obtain ⟨x, u, y, v, z, ho, hl, hu, hv, hu', hv', hne⟩ := cross_iff.1 h
  refine ⟨x.length + b * u.length + y.length + z.length, ?_⟩
  let w (i : Fin (b + 1)) := x ++ (rep i u ++ (y ++ (rep (b - i) v ++ z)))
  have := (finite_tables' (ops := ops) (g := g) (q := q) (x.length + b * u.length + y.length + z.length)).to_subtype
  rw [← Nat.card_coe_set_eq, ← Nat.succ_le_iff]
  conv_lhs => rw [← Nat.card_fin b.succ]
  have tw (i : Fin (b + 1)) := table_loops (ops := ops) (g := g) (q := q) (x := x) (u := rep i u) (y := y)
    (v := rep (b - i) v) (z := z) (loop_rep (ops := ops) hu hu' i).1 (loop_rep (ops := ops) hv hv' _).1
    (loop_rep (ops := ops) hu hu' i).2.1 (loop_rep (ops := ops) hv hv' _).2.1
  simp only [(loop_rep (ops := ops) hu hu' _).2.2, (loop_rep (ops := ops) hv hv' _).2.2] at tw
  have lt {i j : Fin (b + 1)} (hij : i < j) : correctionTable ops g q (w i) ≠ correctionTable ops g q (w j) := by
    intro e
    simp only [w] at e
    rw [tw, tw] at e
    have e := List.append_cancel_left e
    obtain ⟨d, hd⟩ : ∃ d, j.1 = i.1 + (d + 1) := ⟨j.1 - i.1 - 1, by have : i.1 < j.1 := hij; omega⟩
    have hb : b - i.1 = (d + 1) + (b - j.1) := by have := j.2; omega
    rw [hd, rep_add, List.append_assoc] at e
    have e := List.append_cancel_left e
    rw [← hd, hb, rep_add] at e
    simp only [← List.append_assoc] at e
    have e := List.append_cancel_right (List.append_cancel_right e)
    exact hne (root (by simp [length_table, hl]) d _ e.symm)
  refine Nat.card_le_card_of_injective (fun i => ⟨_, w i, ⟨?_, ?_⟩, rfl⟩) fun i j e => ?_
  · have : i.1 * u.length + (b - i.1) * u.length = b * u.length := by rw [← Nat.add_mul]; congr 1; omega
    simp only [w, List.length_append, length_rep, ← hl]; omega
  · intro f hf
    simp only [w, List.mem_append] at hf
    apply ho
    simp only [List.mem_append]
    rcases hf with hf | hf | hf | hf | hf
    exacts [by simp [hf], by simp [mem_rep hf], by simp [hf], by simp [mem_rep hf], by simp [hf]]
  · have e := congrArg Subtype.val e
    obtain h | h | h := lt_trichotomy i j
    exacts [(lt h e).elim, h, (lt h e.symm).elim]

private theorem pigeon {N : Type} [Finite N] (c : ℕ → N) (m : ℕ) :
    ∃ i j, m ≤ i ∧ i < j ∧ j ≤ m + Nat.card N ∧ c i = c j := by
  have := Fintype.ofFinite N
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Nat.card N + 1) => c (m + k))
    (by simp [Nat.card_eq_fintype_card])
  have h1 := i.2
  have h2 := j.2
  obtain h | h := lt_or_gt_of_ne (fun e => hij (Fin.ext e) : i.1 ≠ j.1)
  · exact ⟨m + i, m + j, by omega, by omega, by omega, e⟩
  · exact ⟨m + j, m + i, by omega, by omega, by omega, e.symm⟩

private theorem loop_split {h : List (Q → Q)} {i j : ℕ} (hij : i < j) (hj : j ≤ h.length)
    (e : (run (h.take i) q, run (h.drop i)) = (run (h.take j) q, run (h.drop j))) :
    ∃ u, u ≠ [] ∧ h.drop i = u ++ h.drop j ∧ run u (run (h.take i) q) = run (h.take i) q ∧
      run (h.drop i) = run (h.drop j) ∧ run (h.drop j) ∘ run u = run (h.drop j) := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only at e1 e2
  have hd : h.drop i = (h.drop i).take (j - i) ++ h.drop j := by
    conv_lhs => rw [← List.take_append_drop (j - i) (h.drop i), List.drop_drop]
    congr 2; omega
  have ht : h.take j = h.take i ++ (h.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; omega
  refine ⟨(h.drop i).take (j - i), ?_, hd, ?_, e2, ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this; omega
  · rw [← run_append, ← ht, e1]
  · rw [← run_append', ← hd, e2]

private theorem bounded_of_not_cross [Finite Q] (hC : ¬ Cross ops g q) :
    ∃ b, ∀ n, (correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard ≤ b := by
  classical
  let N := Q × (Q → Q)
  let c := Nat.card N
  let IsLoop (p : N) (u : List (Q → Q)) : Prop := u ≠ [] ∧ (∀ f ∈ u, f ∈ ops) ∧ run u p.1 = p.1 ∧
    p.2 ∘ run u = p.2 ∧ ∃ x : List (Q → Q), (∀ f ∈ x, f ∈ ops) ∧ run x q = p.1
  let W (p : N) : List (ops → A) := if h : ∃ u, IsLoop p u then correctionTable ops (g ∘ p.2) p.1 h.choose else []
  have key {p : N} (hp : ∃ u, IsLoop p u) {y v z : List (Q → Q)} (ho : ∀ f ∈ y ++ v ++ z, f ∈ ops) (hv0 : v ≠ [])
      (hz : p.2 = run (y ++ z)) (hv : run v (run y p.1) = run y p.1) (hv' : run z ∘ run v = run z) :
      correctionTable ops (g ∘ run z) p.1 y = (rep y.length (W p)).take y.length := by
    obtain ⟨hu0, hou, hu, hu', x, hx, hxp⟩ := hp.choose_spec
    set u := hp.choose
    have hW : W p = correctionTable ops (g ∘ p.2) p.1 u := dite_eq_left hp
    have hW0 : W p ≠ [] := by
      rw [← List.length_pos_iff, hW, length_table]; exact List.length_pos_iff.2 hu0
    obtain ⟨k, hk⟩ : ∃ k, v.length = k + 1 := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hv0)
    have hgu : (g ∘ p.2) ∘ run u = g ∘ p.2 := by rw [Function.comp_assoc, hu']
    have hgv : (g ∘ run z) ∘ run v = g ∘ run z := by rw [Function.comp_assoc, hv']
    obtain ⟨a1, a2, a3⟩ := loop_rep (ops := ops) hu hgu (k + 1)
    obtain ⟨b1, b2, -⟩ := loop_rep (ops := ops) hv hgv u.length
    have e : rep (k + 1) (W p) ++ correctionTable ops (g ∘ run z) p.1 y = correctionTable ops (g ∘ run z) p.1 y ++
        correctionTable ops (g ∘ run z) (run y p.1) (rep u.length v) := by
      by_contra hne
      refine hC (cross_iff.2 ⟨x, rep (k + 1) u, y, rep u.length v, z, ?_, ?_, ?_⟩)
      · intro f hf
        simp only [List.mem_append] at hf ho
        rcases hf with (((hf | hf) | hf) | hf) | hf
        exacts [hx f hf, hou f (mem_rep hf), ho f (by simp [hf]), ho f (by simp [mem_rep hf]), ho f (by simp [hf])]
      · rw [length_rep, length_rep, hk, Nat.mul_comm]
      · rw [hxp, ← hz, a3, ← hW]
        exact ⟨a1, b1, a2, b2, hne⟩
    have := eq_take hW0 k e
    rwa [length_table] at this
  let B : Set (List (Q → Q)) := {l | l.length ≤ 2 * c}
  have hB : B.Finite := List.finite_length_le (Q → Q) (2 * c)
  let D : Set (List (Q → Q) × N × Q × List (Q → Q)) := B ×ˢ Set.univ ×ˢ Set.univ ×ˢ B
  have hD : D.Finite := hB.prod (Set.finite_univ.prod (Set.finite_univ.prod hB))
  refine ⟨B.ncard + D.ncard, fun n => ?_⟩
  let G (d : List (Q → Q) × N × Q × List (Q → Q)) : List (ops → A) :=
    correctionTable ops (g ∘ d.2.1.2) q d.1 ++
      ((rep (n - d.1.length - d.2.2.2.length) (W d.2.1)).take (n - d.1.length - d.2.2.2.length) ++
        correctionTable ops g d.2.2.1 d.2.2.2)
  have sub : correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops} ⊆
      correctionTable ops g q '' B ∪ G '' D := by
    rintro _ ⟨h, ⟨hn, ho⟩, rfl⟩
    by_cases hc : n ≤ 2 * c
    · exact .inl ⟨h, hn.trans_le hc, rfl⟩
    right
    let node (k : ℕ) : N := (run (h.take k) q, run (h.drop k))
    obtain ⟨i, i', -, hi, hi', ei⟩ := pigeon node 0
    obtain ⟨j, j', hj0, hj, hj', ej⟩ := pigeon node (n - c)
    have hi' : i' ≤ c := by simpa using hi'
    have hj' : j' ≤ n - c + c := hj'
    obtain ⟨u, hu0, hu1, hu2, hu3, hu4⟩ := loop_split hi (by omega) ei
    obtain ⟨v, hv0, hv1, hv2, hv3, hv4⟩ := loop_split hj (by omega) ej
    have hij : i ≤ j := by omega
    obtain ⟨y, hy⟩ : ∃ y, y = (h.drop i).take (j - i) := ⟨_, rfl⟩
    have hyl : y.length = j - i := by rw [hy]; simp; omega
    have hd : h.drop i = y ++ h.drop j := by
      conv_lhs => rw [← List.take_append_drop (j - i) (h.drop i), List.drop_drop]
      rw [hy]; congr 2; omega
    have ht : run (h.take j) q = run y (run (h.take i) q) := by
      rw [← run_append, hy, ← List.take_add]; congr 2; omega
    have hz : run (h.drop i) = run (y ++ h.drop j') := by
      rw [hd, run_append', run_append', hv3]
    have mem_drop {k f} (hf : f ∈ h.drop k) : f ∈ ops := ho f (List.mem_of_mem_drop hf)
    have k1 := key (p := node i) (y := y) (v := v) (z := h.drop j')
      ⟨u, hu0, fun f hf => mem_drop (k := i) (hu1 ▸ List.mem_append_left _ hf), hu2, by
        show run (h.drop i) ∘ run u = run (h.drop i)
        rw [hu3, hu4], h.take i, fun f hf => ho f (List.mem_of_mem_take hf), rfl⟩
      (fun f hf => mem_drop (k := i) (by rw [hd, hv1, ← List.append_assoc]; exact hf)) hv0 hz
      (by show run v (run y (run (h.take i) q)) = _; rw [← ht]; exact hv2) hv4
    have hlz : (h.drop j).length = n - j := by simp [hn]
    have hla : (h.take i).length = i := by simp; omega
    refine ⟨(h.take i, node i, run (h.take j) q, h.drop j), ⟨?_, trivial, trivial, ?_⟩, ?_⟩
    · show (h.take i).length ≤ 2 * c; omega
    · show (h.drop j).length ≤ 2 * c; omega
    · have hm : n - (h.take i).length - (h.drop j).length = y.length := by omega
      simp only [G, hm]
      rw [← k1]
      conv_rhs => rw [← List.take_append_drop i h, correctionTable_append, hd, correctionTable_append, ← hd, ← ht, hv3]
  refine (Set.ncard_le_ncard sub ((hB.image _).union (hD.image _))).trans ((Set.ncard_union_le _ _).trans ?_)
  exact Nat.add_le_add (Set.ncard_image_le hB) (Set.ncard_image_le hD)

theorem correctionTables_unbounded : correctionTables_unbounded_iff.statement := by
  intro Q A _ ops g q
  constructor
  · intro h
    by_contra hC
    exact h (bounded_of_not_cross hC)
  · rintro h ⟨b, hb⟩
    obtain ⟨n, hn⟩ := unbounded_of_cross h b
    exact absurd (hb n) (not_le.2 hn)

end Cascade.Withdrawal.Revision
