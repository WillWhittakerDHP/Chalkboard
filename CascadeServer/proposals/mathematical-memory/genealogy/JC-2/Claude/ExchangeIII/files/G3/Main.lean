import Z1

/-! Sayings about the record itself. -/
set_option autoImplicit false
namespace G3
open Classical Set

variable {N W : Type}

/-- `R i X`: the situations in which all that `i` has said is so, if `X` are the parties not at fault. -/
abbrev Rec (N W : Type) := N → Set N → Set W
/-- `X` is a verdict on the record: not at fault are exactly those whose sayings can all be so, given `X`. -/
def Verdict (R : Rec N W) (X : Set N) : Prop := ∀ i, i ∈ X ↔ (R i X).Nonempty

/-- Sayings only about an outside world: one verdict, and it is Z1's. -/
theorem outside (r : N → Set W) (X : Set N) :
    Verdict (fun i _ => r i) X ↔ X = {i | ¬ Z1.Wrong W r i} := by
  rw [Set.ext_iff]; simp only [Verdict, Z1.Wrong, mem_ofPred_eq, nonempty_iff_ne_empty, ne_eq]

/-! ## 1. When every record has a definite verdict -/

/-- What `i` says depends only on the standing of those `i` looks at. -/
def Along (D : N → N → Prop) (R : Rec N W) : Prop :=
  ∀ i X Y, (∀ j, D i j → (j ∈ X ↔ j ∈ Y)) → R i X = R i Y

theorem wf_unique {D : N → N → Prop} (wf : WellFounded fun j i => D i j) {R : Rec N W} (h : Along D R) :
    ∃! X, Verdict R X := by
  let f : N → Prop := wf.fix fun i ih => (R i {j | ∃ d : D i j, ih j d}).Nonempty
  have hf : ∀ i, f i ↔ (R i {j | f j}).Nonempty := fun i => by
    have e : f i = (R i {j | ∃ _ : D i j, f j}).Nonempty := wf.fix_eq _ i
    rw [e, h i {j | ∃ _ : D i j, f j} {j | f j} fun j d => by simp [d]]
  refine ⟨{j | f j}, hf, fun Y hY => Set.ext fun i => ?_⟩
  induction i using wf.induction with
  | _ i ih => rw [hY i, h i Y {j | f j} fun j d => ih j d]; exact (hf i).symm

/-- MAIN 1. Every record of sayings along `D` has exactly one verdict iff looking never goes on for ever;
and already "never two verdicts" requires this. -/
theorem definite_iff [Nonempty W] (D : N → N → Prop) :
    ((∀ R : Rec N W, Along D R → ∃! X, Verdict R X) ↔ WellFounded fun j i => D i j) ∧
    ((∀ R : Rec N W, Along D R → ∀ X Y, Verdict R X → Verdict R Y → X = Y) ↔ WellFounded fun j i => D i j) := by
  have key : (∀ R : Rec N W, Along D R → ∀ X Y, Verdict R X → Verdict R Y → X = Y) →
      WellFounded fun j i => D i j := by
    intro h
    rw [WellFounded.wellFounded_iff_has_min]
    intro M hM
    by_contra k
    push Not at k
    let R : Rec N W := fun i X => {_w | i ∈ M ∧ ∃ j ∈ M, D i j ∧ j ∈ X}
    have a : Along D R := fun i X Y e => by
      ext w
      exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ => and_congr_right fun d => e j d
    have v1 : Verdict R ∅ := fun i => by simp [R]
    have v2 : Verdict R M := fun i => by
      constructor
      · intro hi
        obtain ⟨j, hj, d⟩ := k i hi
        exact ⟨Classical.arbitrary W, hi, j, hj, d, hj⟩
      · rintro ⟨w, hi, _⟩; exact hi
    exact hM.ne_empty (h R a _ _ v2 v1)
  refine ⟨⟨fun h => key fun R a X Y hX hY => (h R a).unique hX hY, fun wf R a => wf_unique wf a⟩,
    ⟨key, fun wf R a X Y hX hY => (wf_unique wf a).unique hX hY⟩⟩

/-- MAIN 1'. With finitely many parties "never without a verdict" requires the same. -/
theorem never_none_iff [Nonempty W] [Finite N] (D : N → N → Prop) :
    (∀ R : Rec N W, Along D R → ∃ X, Verdict R X) ↔ WellFounded fun j i => D i j := by
  refine ⟨fun h => ?_, fun wf R a => (wf_unique wf a).exists⟩
  rw [WellFounded.wellFounded_iff_has_min]
  intro M ⟨m, hm⟩
  by_contra k
  push Not at k
  choose! g gM gD using k
  have itM : ∀ n, g^[n] m ∈ M := fun n => by
    induction n with
    | zero => exact hm
    | succ n ih => rw [Function.iterate_succ_apply']; exact gM _ ih
  obtain ⟨p, q, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => g^[n] m
  wlog lt : p < q generalizing p q
  · exact this q p ne.symm e.symm (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = g^[p] m := ⟨_, rfl⟩
  have per : ∃ n, 0 < n ∧ g^[n] b = b := ⟨q - p, by omega, by
    rw [hb, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]; exact e.symm⟩
  have bM : ∀ n, g^[n] b ∈ M := fun n => by rw [hb, ← Function.iterate_add_apply]; exact itM _
  let R : Rec N W := fun i X => {_w | i ∈ M ∧ (if i = b then g i ∉ X else g i ∈ X)}
  have a : Along D R := fun i X Y e => by
    ext w
    refine and_congr_right fun hi => ?_
    have := e _ (gD i hi)
    split_ifs <;> simp [this]
  obtain ⟨X, hX⟩ := h R a
  have hX' : ∀ i ∈ M, i ∈ X ↔ if i = b then g i ∉ X else g i ∈ X := fun i hi => by
    rw [hX i]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨Classical.arbitrary W, hi, h⟩⟩
  have walk : ∀ n, n < Nat.find per → (b ∈ X ↔ g^[n + 1] b ∉ X) := fun n => by
    induction n with
    | zero => intro _; simpa using hX' b (bM 0)
    | succ n ih =>
      intro hn
      have nb : g^[n + 1] b ≠ b := fun e => Nat.find_min per hn ⟨by omega, e⟩
      have := hX' _ (bM (n + 1))
      rw [ite_eq_right nb, ← Function.iterate_succ_apply' g] at this
      rw [ih (by omega), this]
  have sp := Nat.find_spec per
  have := walk (Nat.find per - 1) (by omega)
  rw [Nat.sub_add_cancel sp.1, sp.2] at this
  tauto

/-! ## 2. Accusation. `acc i j`: `i` has said that `j` is at fault; `r i` what else it said. -/

def Acc (acc : N → N → Prop) (r : N → Set W) : Rec N W := fun i X => {w | w ∈ r i ∧ ∀ j, acc i j → j ∉ X}

theorem acc_verdict {acc : N → N → Prop} {r : N → Set W} {X : Set N} :
    Verdict (Acc acc r) X ↔ ∀ i, i ∈ X ↔ (r i).Nonempty ∧ ∀ j, acc i j → j ∉ X :=
  forall_congr' fun _ => iff_congr Iff.rfl ⟨fun ⟨w, h, k⟩ => ⟨⟨w, h⟩, k⟩, fun ⟨⟨w, h⟩, k⟩ => ⟨w, h, k⟩⟩

/-- Two verdicts on one record of accusations are never one inside the other. -/
theorem acc_antichain {acc : N → N → Prop} {r : N → Set W} {X Y : Set N} (hX : Verdict (Acc acc r) X)
    (hY : Verdict (Acc acc r) Y) (h : X ⊆ Y) : X = Y := by
  rw [acc_verdict] at hX hY
  exact h.antisymm fun i hi => (hX i).2 ⟨((hY i).1 hi).1, fun j a k => ((hY i).1 hi).2 j a (h k)⟩

/-- The simplest record without a verdict: "I am at fault". -/
theorem self_accuser (r : Unit → Set W) (h : (r ()).Nonempty) (X : Set Unit) :
    ¬ Verdict (Acc (fun _ _ => True) r) X := by
  rw [acc_verdict]; intro k; have := k (); simp only [h, true_and] at this
  by_cases m : () ∈ X
  · exact this.1 m () trivial m
  · exact m (this.2 fun _ _ => m)

/-- `n+1` parties in a ring, each saying the next is at fault: a verdict exists iff their number is even. -/
theorem ring_iff [Nonempty W] (n : ℕ) :
    (∃ X, Verdict (Acc (fun i j : ZMod (n + 1) => j = i + 1) fun _ => (univ : Set W)) X) ↔ Even (n + 1) := by
  simp only [acc_verdict, univ_nonempty, true_and, forall_eq]
  constructor
  · rintro ⟨X, h⟩
    have w : ∀ k : ℕ, ((k : ZMod (n + 1)) ∈ X ↔ (Even k ↔ (0 : ZMod (n + 1)) ∈ X)) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => have := h k; rw [Nat.cast_succ, Nat.even_add_one]; tauto
    have := w (n + 1)
    rw [ZMod.natCast_self] at this
    tauto
  · intro e
    refine ⟨{i | Even i.val}, fun i => ?_⟩
    simp only [mem_ofPred_eq]
    have hi := ZMod.val_lt i
    have : (i + 1).val = (i.val + 1) % (n + 1) := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [this]
    rcases Nat.lt_or_ge (i.val + 1) (n + 1) with l | l
    · rw [Nat.mod_eq_of_lt l, Nat.even_add_one, not_not]
    · have q : i.val + 1 = n + 1 := by omega
      rw [q, Nat.mod_self]
      rw [← q, Nat.even_add_one] at e
      simp [e]

/-- Two parties who accuse each other: exactly two verdicts, one of them at fault in each. -/
theorem accuse_each_other [Nonempty W] (X : Set Bool) :
    Verdict (Acc (fun i j => j = !i) fun _ => (univ : Set W)) X ↔ X = {true} ∨ X = {false} := by
  simp only [acc_verdict, univ_nonempty, true_and, forall_eq, Set.ext_iff, Bool.forall_bool, mem_singleton_iff]
  by_cases t : true ∈ X <;> by_cases f : false ∈ X <;> simp [t, f]

/-! ## 3. The price of speaking -/

/-- `i` says `p` as well. -/
def more (R : Rec N W) (i : N) (p : Set N → Set W) : Rec N W := fun k X => {w | w ∈ R k X ∧ (k = i → w ∈ p X)}

/-- MAIN 2. When a party says more: of the verdicts in its favour just those are left in which it can all be so;
no verdict against it is lost; every new verdict is against it, and its earlier words were blameless there. -/
theorem price (R : Rec N W) (i : N) (p : Set N → Set W) (X : Set N) :
    (Verdict (more R i p) X ∧ i ∈ X ↔ Verdict R X ∧ i ∈ X ∧ (R i X ∩ p X).Nonempty) ∧
    (Verdict R X → i ∉ X → Verdict (more R i p) X) ∧
    (Verdict (more R i p) X → ¬ Verdict R X → i ∉ X ∧ (R i X).Nonempty ∧ R i X ∩ p X = ∅) := by
  have ne : ∀ k, k ≠ i → more R i p k X = R k X := fun k h => by ext w; simp [more, h]
  have eq : more R i p i X = R i X ∩ p X := by ext w; simp [more]
  have fav : Verdict (more R i p) X ∧ i ∈ X ↔ Verdict R X ∧ i ∈ X ∧ (R i X ∩ p X).Nonempty := by
    constructor
    · rintro ⟨h, hi⟩
      have q := (h i).1 hi
      rw [eq] at q
      refine ⟨fun k => ?_, hi, q⟩
      by_cases e : k = i
      · subst e; exact ⟨fun _ => q.mono inter_subset_left, fun _ => hi⟩
      · rw [← ne k e]; exact h k
    · rintro ⟨h, hi, q⟩
      refine ⟨fun k => ?_, hi⟩
      by_cases e : k = i
      · subst e; rw [eq]; exact ⟨fun _ => q, fun _ => hi⟩
      · rw [ne k e]; exact h k
  refine ⟨fav, fun h hi k => ?_, fun h k => ?_⟩
  · by_cases e : k = i
    · subst e; rw [eq]
      exact ⟨fun m => (hi m).elim, fun q => (hi ((h k).2 (q.mono inter_subset_left))).elim⟩
    · rw [ne k e]; exact h k
  · have hi : i ∉ X := fun m => k (fav.1 ⟨h, m⟩).1
    refine ⟨hi, ?_, ?_⟩
    · by_contra q
      refine k fun j => ?_
      by_cases e : j = i
      · subst e; exact ⟨fun m => (hi m).elim, fun m => (q m).elim⟩
      · rw [← ne j e]; exact h j
    · rw [← not_nonempty_iff_eq_empty, ← eq]; exact fun q => hi ((h i).2 q)

/-- Nobody can talk itself out of fault: a party clear in every verdict after saying more was so before,
and if a verdict exists after it has spoken in its favour, it existed already. -/
theorem no_self_vindication (R : Rec N W) (i : N) (p : Set N → Set W) :
    ((∀ X, Verdict (more R i p) X → i ∈ X) → ∀ X, Verdict R X → i ∈ X) ∧
    ((∃ X, Verdict (more R i p) X ∧ i ∈ X) → ∃ X, Verdict R X ∧ i ∈ X) :=
  ⟨fun h X hX => by_contra fun k => k (h X ((price R i p X).2.1 hX k)),
    fun ⟨X, h⟩ => ⟨X, ((price R i p X).1.1 h).1, h.2⟩⟩

/-- Saying what holds in every verdict loses none; -/
theorem truth_keeps (R : Rec N W) (i : N) (p : Set N → Set W) (t : ∀ X, Verdict R X → p X = univ) (X : Set N)
    (h : Verdict R X) : Verdict (more R i p) X := by
  by_cases hi : i ∈ X
  · exact ((price R i p X).1.2 ⟨h, hi, by rw [t X h, inter_univ]; exact (h i).1 hi⟩).1
  · exact (price R i p X).2.1 h hi

/-- MAIN 3. but it can open a question. `true` has said that `false` is at fault, and the one verdict is that `true` is.
`false` says just that; now there is a second verdict, against `false`. -/
theorem truth_opens [Nonempty W] :
    let R : Rec Bool W := Acc (fun i j => i = true ∧ j = false) fun _ => univ
    let p : Set Bool → Set W := fun X => {_w | true ∉ X}
    (∀ X, Verdict R X ↔ X = {false}) ∧ (∀ X, Verdict R X → p X = univ) ∧
      ∀ X, Verdict (more R false p) X ↔ X = {true} ∨ X = {false} := by
  intro R p
  have a : ∀ X, Verdict R X ↔ X = {false} := fun X => by
    simp only [R, acc_verdict, univ_nonempty, true_and, Set.ext_iff, Bool.forall_bool, mem_singleton_iff]
    by_cases t : true ∈ X <;> by_cases f : false ∈ X <;> simp [t, f]
  refine ⟨a, fun X h => ?_, fun X => ?_⟩
  · rw [(a X).1 h]; simp [p]
  · rw [← accuse_each_other (W := W)]
    refine forall_congr' fun k => ?_
    have : more R false p k X = Acc (fun i j => j = !i) (fun _ => (univ : Set W)) k X := by
      ext w; cases k <;> simp [more, R, p, Acc]
    rw [this]

/-! ### A newcomer, of whom nobody has yet spoken -/

def old (X : Set (Option N)) : Set N := {i | some i ∈ X}
def join (R : Rec N W) (s : Set (Option N) → Set W) : Rec (Option N) W
  | some i, X => R i (old X)
  | none, X => s X

theorem join_iff (R : Rec N W) (s : Set (Option N) → Set W) (X : Set (Option N)) :
    Verdict (join R s) X ↔ Verdict R (old X) ∧ (none ∈ X ↔ (s X).Nonempty) :=
  ⟨fun h => ⟨fun i => h (some i), h none⟩, fun ⟨h, k⟩ i => by cases i; exacts [k, h _]⟩

theorem old_eq {X : Set (Option N)} {Y : Set N} :
    old X = Y ↔ X = some '' Y ∨ X = insert none (some '' Y) := by
  constructor
  · rintro rfl
    by_cases h : none ∈ X
    · right; ext i; cases i <;> simp [old, h]
    · left; ext i; cases i <;> simp [old, h]
  · rintro (rfl | rfl) <;> · ext i; simp [old]

/-- MAIN 4. A newcomer rules out a verdict iff there its words could be so just in case it is at fault. -/
theorem newcomer_removes_iff (R : Rec N W) (s : Set (Option N) → Set W) {Y : Set N} (hY : Verdict R Y) :
    (¬ ∃ X, Verdict (join R s) X ∧ old X = Y) ↔
      (s (some '' Y)).Nonempty ∧ s (insert none (some '' Y)) = ∅ := by
  have o1 : old (some '' Y) = Y := old_eq.2 (.inl rfl)
  have o2 : old (insert none (some '' Y)) = Y := old_eq.2 (.inr rfl)
  rw [← not_nonempty_iff_eq_empty]
  constructor
  · intro h
    push Not at h
    have h1 := fun k => h _ ((join_iff R s _).2 ⟨o1.symm ▸ hY, k⟩) o1
    have h2 := fun k => h _ ((join_iff R s _).2 ⟨o2.symm ▸ hY, k⟩) o2
    simp only [mem_image, reduceCtorEq, and_false, exists_false, false_iff, mem_insert_iff, true_or, true_iff,
      imp_false, not_not] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ ⟨X, hX, e⟩
    have k := ((join_iff R s X).1 hX).2
    rcases old_eq.1 e with rfl | rfl
    · simp [h1] at k
    · simp [h2] at k

/-- A newcomer who says nothing of itself neither settles nor opens anything. -/
theorem quiet (R : Rec N W) (s : Set N → Set W) {Y : Set N} (hY : Verdict R Y) :
    ∃! X, Verdict (join R fun X => s (old X)) X ∧ old X = Y := by
  refine ⟨{i | i.elim (s Y).Nonempty (· ∈ Y)}, ?_, ?_⟩
  · have e : old {i : Option N | i.elim (s Y).Nonempty (· ∈ Y)} = Y := by ext i; simp [old]
    refine ⟨(join_iff _ _ _).2 ⟨e.symm ▸ hY, ?_⟩, e⟩
    rw [e]; simp
  · rintro X ⟨h, rfl⟩
    have k := ((join_iff _ _ _).1 h).2
    ext i; cases i
    · simpa using k
    · simp [old]

/-- MAIN 5. A newcomer who accuses others only neither settles nor opens anything; -/
theorem accusing_others (R : Rec N W) (A : Set N) (r : Set W) {Y : Set N} (hY : Verdict R Y) :
    ∃! X, Verdict (join R fun X => {w | w ∈ r ∧ ∀ j ∈ A, some j ∉ X}) X ∧ old X = Y :=
  quiet R (fun Z => {w | w ∈ r ∧ ∀ j ∈ A, j ∉ Z}) hY

/-- one who accuses itself as well is at fault whatever the verdict, and the verdicts left are those that clear
somebody else it accuses. -/
theorem sacrifice (R : Rec N W) (A : Set N) {r : Set W} (hr : r.Nonempty) (X : Set (Option N)) :
    Verdict (join R fun X => {w | w ∈ r ∧ none ∉ X ∧ ∀ j ∈ A, some j ∉ X}) X ↔
      Verdict R (old X) ∧ none ∉ X ∧ ∃ j ∈ A, j ∈ old X := by
  rw [join_iff]
  refine and_congr_right fun _ => ?_
  have : ({w | w ∈ r ∧ none ∉ X ∧ ∀ j ∈ A, some j ∉ X} : Set W).Nonempty ↔ none ∉ X ∧ ∀ j ∈ A, some j ∉ X :=
    ⟨fun ⟨_, h⟩ => h.2, fun h => hr.imp fun _ m => ⟨m, h⟩⟩
  rw [this]
  by_cases h : none ∈ X <;> simp [h, old]

/-- If "or" may be said of itself, one saying leaves any chosen verdicts, and its speaker is not at fault:
"it is one of `K`, or I am at fault". -/
theorem settle_free [Nonempty W] (R : Rec N W) (K : Set (Set N)) (X : Set (Option N)) :
    Verdict (join R fun X => {_w | old X ∈ K ∨ none ∉ X}) X ↔ Verdict R (old X) ∧ old X ∈ K ∧ none ∈ X := by
  rw [join_iff]
  refine and_congr_right fun _ => ?_
  have : ({_w | old X ∈ K ∨ none ∉ X} : Set W).Nonempty ↔ old X ∈ K ∨ none ∉ X := by
    simp [Set.Nonempty]
  rw [this]; tauto

/-- For each `d ∈ D` somebody new says "`d` is at fault, and so am I". -/
def saved (R : Rec N W) (D : Set N) : Rec (N ⊕ D) W := fun i X =>
  i.elim (fun i => R i (Sum.inl ⁻¹' X)) fun d => {_w | Sum.inl d.1 ∉ X ∧ Sum.inr d ∉ X}

/-- MAIN 6. What is left is just the verdicts that clear all of `D`; the new speakers are at fault. -/
theorem chorus (R : Rec N W) (D : Set N) [Nonempty W] (X : Set (N ⊕ D)) :
    Verdict (saved R D) X ↔ ∃ Y, Verdict R Y ∧ D ⊆ Y ∧ X = Sum.inl '' Y := by
  constructor
  · intro h
    have h2 : ∀ d : D, Sum.inr d ∉ X ∧ Sum.inl d.1 ∈ X := fun d => by
      have := h (.inr d)
      simp only [saved, Sum.elim_inr, Set.Nonempty, mem_ofPred_eq, exists_const] at this
      tauto
    refine ⟨Sum.inl ⁻¹' X, fun i => h (.inl i), fun d hd => (h2 ⟨d, hd⟩).2, ?_⟩
    ext i; rcases i with i | d
    · simp
    · simp [(h2 d).1]
  · rintro ⟨Y, hY, hD, rfl⟩ i
    rcases i with i | d
    · have : (Sum.inl ⁻¹' (Sum.inl '' Y : Set (N ⊕ D))) = Y := by ext; simp
      simp only [saved, Sum.elim_inl, this]
      simpa using hY i
    · simp [saved, Set.Nonempty, hD d.2]

/-- So any verdict on a record of accusations can be made the only one, by accusing alone. -/
theorem any_verdict_can_be_settled (acc : N → N → Prop) (r : N → Set W) [Nonempty W] {K : Set N}
    (hK : Verdict (Acc acc r) K) (X : Set (N ⊕ K)) : Verdict (saved (Acc acc r) K) X ↔ X = Sum.inl '' K := by
  rw [chorus]
  constructor
  · rintro ⟨Y, hY, h, rfl⟩; rw [← acc_antichain hK hY h]
  · rintro rfl; exact ⟨K, hK, subset_rfl, rfl⟩

/-! ## 4. Speaking in turn. Each speaks once and is judged then; who has not been faulted counts as not at fault -/

def step (c : N → Set N → Prop) (X : Set N) (i : N) : Set N := {j | j ∈ X ∧ (j = i → c i X)}
def run (c : N → Set N → Prop) (l : List N) (X : Set N) : Set N := l.foldl (step c) X
def Fixed (c : N → Set N → Prop) (X : Set N) : Prop := ∀ i, i ∈ X ↔ c i X
theorem verdict_fixed (R : Rec N W) (X : Set N) : Verdict R X ↔ Fixed (fun i X => (R i X).Nonempty) X := Iff.rfl
/-- everybody speaks, once -/
def Turn (l : List N) : Prop := l.Nodup ∧ ∀ i, i ∈ l
/-- Opposition: the more are at fault, the better for what one said. Support: the reverse. -/
def Opposed (c : N → Set N → Prop) : Prop := ∀ i X Y, X ⊆ Y → c i Y → c i X
def Supporting (c : N → Set N → Prop) : Prop := ∀ i X Y, X ⊆ Y → c i X → c i Y

variable {c : N → Set N → Prop}

theorem run_sub (l : List N) : ∀ X, run c l X ⊆ X := by
  induction l with
  | nil => exact fun X => subset_rfl
  | cons a t ih => exact fun X => (ih _).trans fun _ h => h.1

theorem run_keep (l : List N) : ∀ X i, i ∉ l → i ∈ X → i ∈ run c l X := by
  induction l with
  | nil => exact fun X i _ h => h
  | cons a t ih =>
    intro X i h hi
    simp only [List.mem_cons, not_or] at h
    exact ih _ i h.2 ⟨hi, fun e => (h.1 e).elim⟩

/-- Among opponents nobody is wrongly cleared, in any order. -/
theorem cleared_rightly (op : Opposed c) (l : List N) : ∀ X, ∀ i ∈ l, i ∈ run c l X → c i (run c l X) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    intro X i hi h
    rcases List.mem_cons.1 hi with rfl | hi
    · exact op _ _ X ((run_sub (_ :: t) X)) ((run_sub t _ h).2 rfl)
    · exact ih _ i hi h

/-- So what an order leaves is a verdict iff nobody was faulted who is right in hindsight. -/
theorem hindsight (op : Opposed c) {l : List N} (hl : Turn l) :
    Fixed c (run c l univ) ↔ ∀ i, i ∉ run c l univ → ¬ c i (run c l univ) :=
  ⟨fun h i hi k => hi ((h i).2 k), fun h i => ⟨cleared_rightly op l _ i (hl.2 i), fun k => by_contra fun q => h i q k⟩⟩

theorem run_append (l m : List N) (X : Set N) : run c (l ++ m) X = run c m (run c l X) := List.foldl_append

/-- MAIN 7. Among opponents every verdict is what some order of speaking leaves (those at fault speak first).
Hence: the record has a verdict iff in some order nobody is wrongly faulted. -/
theorem every_verdict_has_an_order [Finite N] (op : Opposed c) :
    (∀ X, Fixed c X → ∃ l, Turn l ∧ run c l univ = X) ∧
    ((∃ X, Fixed c X) ↔ ∃ l, Turn l ∧ ∀ i, i ∉ run c l univ → ¬ c i (run c l univ)) := by
  have := Fintype.ofFinite N
  have main : ∀ X, Fixed c X → ∃ l, Turn l ∧ run c l univ = X := by
    intro X hX
    have a : ∀ l : List N, (∀ i ∈ l, i ∉ X) → ∀ Y, X ⊆ Y → run c l Y = {i | i ∈ Y ∧ i ∉ l} := fun l => by
      induction l with
      | nil => intro _ Y _; simp [run]
      | cons b t ih =>
        intro h Y hY
        have hb : ¬ c b Y := fun k => h b (by simp) ((hX b).2 (op b _ _ hY k))
        have e : step c Y b = {i | i ∈ Y ∧ i ≠ b} := by ext i; simp [step, hb]
        have sub : X ⊆ step c Y b := fun i hi => by
          rw [e]; exact ⟨hY hi, fun q => h b (by simp) (q ▸ hi)⟩
        change run c t (step c Y b) = _
        rw [ih (fun i hi => h i (by simp [hi])) _ sub, e]
        ext i; simp [and_assoc]
    have b : ∀ l : List N, (∀ i ∈ l, i ∈ X) → run c l X = X := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons b t ih =>
        intro h
        have e : step c X b = X := by
          ext i; simp [step, (hX b).1 (h b (by simp))]
        change run c t (step c X b) = X
        rw [e]; exact ih fun i hi => h i (by simp [hi])
    refine ⟨(Finset.univ.filter (· ∉ X)).toList ++ (Finset.univ.filter (· ∈ X)).toList, ⟨?_, fun i => ?_⟩, ?_⟩
    · refine List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) fun i h h' => ?_
      simp at h h'; exact h h'
    · by_cases h : i ∈ X <;> simp [h]
    · rw [run_append, a _ (by simp) _ (subset_univ _)]
      have : {i | i ∈ univ ∧ i ∉ (Finset.univ.filter (· ∉ X)).toList} = X := by ext i; simp
      rw [this, b _ (by simp)]
  refine ⟨main, fun ⟨X, hX⟩ => ?_, fun ⟨l, hl, h⟩ => ⟨_, (hindsight op hl).2 h⟩⟩
  obtain ⟨l, hl, rfl⟩ := main X hX
  exact ⟨l, hl, (hindsight op hl).1 hX⟩

/-- Among supporters speaking in turn reaches at most one verdict, the most lenient, whatever others there are. -/
theorem support_one (su : Supporting c) (l : List N) {Y : Set N} (hY : Fixed c Y) : Y ⊆ run c l univ := by
  have : ∀ (l : List N) X, Y ⊆ X → Y ⊆ run c l X := fun l => by
    induction l with
    | nil => exact fun X h => h
    | cons a t ih => exact fun X h => ih _ fun i hi => ⟨h hi, fun e => su a _ _ h ((hY a).1 (e ▸ hi))⟩
  exact this l _ (subset_univ _)

/-- Two who vouch for each other: two verdicts, and every order leaves the same one. -/
theorem vouch :
    let c : Bool → Set Bool → Prop := fun i X => (!i) ∈ X
    (∀ X, Fixed c X ↔ X = univ ∨ X = ∅) ∧ ∀ l, run c l univ = univ := by
  intro c
  have a : ∀ X, Fixed c X ↔ X = univ ∨ X = ∅ := fun X => by
    simp only [Fixed, c, Set.ext_iff, Bool.forall_bool, mem_univ, mem_empty_iff_false]
    by_cases t : true ∈ X <;> by_cases f : false ∈ X <;> simp [t, f]
  exact ⟨a, fun l => univ_subset_iff.1 (support_one (c := c) (fun i X Y h k => h k) l ((a _).2 (.inl rfl)))⟩

/-! ### In every order, in some, in none -/

def accuse (acc : N → N → Prop) : N → Set N → Prop := fun i X => ∀ j, acc i j → j ∉ X
theorem accuse_opposed (acc : N → N → Prop) : Opposed (accuse acc) := fun _ _ _ h k j a m => k j a (h m)
theorem accuse_verdict [Nonempty W] (acc : N → N → Prop) (X : Set N) :
    Verdict (Acc acc fun _ => (univ : Set W)) X ↔ Fixed (accuse acc) X := by
  simp [acc_verdict, Fixed, accuse]

/-- A circle: some parties who accuse nobody outside it, and none of whom accuses itself. -/
def Circle (acc : N → N → Prop) (C : Set N) : Prop := C.Nonempty ∧ ∀ m ∈ C, ∀ j, acc m j → j ∈ C ∧ j ≠ m

/-- The last of a circle to speak is cleared. -/
theorem circle_clears {acc : N → N → Prop} {C : Set N} (hC : Circle acc C) (l : List N) :
    ∀ X, l.Nodup → (∃ m ∈ C, m ∈ l) → (∀ m ∈ C, m ∈ l → m ∈ X) → ∃ w ∈ C, w ∈ run (accuse acc) l X := by
  induction l with
  | nil => rintro X _ ⟨m, _, h⟩; simp at h
  | cons a t ih =>
    intro X nd hm hX
    obtain ⟨at', nt⟩ := List.nodup_cons.1 nd
    by_cases more : ∃ m ∈ C, m ∈ t
    · exact ih _ nt more fun m hc ht => ⟨hX m hc (by simp [ht]), fun e => (at' (e ▸ ht)).elim⟩
    · push Not at more
      obtain ⟨m, hc, h⟩ := hm
      have e : m = a := (List.mem_cons.1 h).resolve_right (more m hc)
      subst e
      by_cases o : ∃ w ∈ C, w ∈ X ∧ w ≠ m
      · obtain ⟨w, wc, wx, wa⟩ := o
        exact ⟨w, wc, run_keep t _ w (more w wc) ⟨wx, fun e => (wa e).elim⟩⟩
      · push Not at o
        refine ⟨m, hc, run_keep t _ m at' ⟨hX m hc h, fun _ j hj k => ?_⟩⟩
        obtain ⟨jc, jm⟩ := hC.2 m hc j hj
        exact jm (o j jc k)

/-- Without a circle inside `A`, all of `A` can be faulted by speaking first in a suitable order. -/
theorem all_faulted {acc : N → N → Prop} (n : ℕ) : ∀ A : Finset N, A.card = n →
    (∀ C : Set N, C ⊆ A → ¬ Circle acc C) →
    ∃ l : List N, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ A) ∧ run (accuse acc) l univ = {i | i ∉ A} := by
  induction n with
  | zero => intro A h _; rw [Finset.card_eq_zero] at h; subst h; exact ⟨[], by simp [run]⟩
  | succ n ih =>
    intro A h no
    have ne : (A : Set N).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos]; omega
    have := no A subset_rfl
    simp only [Circle, ne, true_and] at this
    push Not at this
    obtain ⟨m, hm, j, hj, out⟩ := this
    have hm : m ∈ A := hm
    obtain ⟨l, nd, mem, e⟩ := ih (A.erase m) (by rw [Finset.card_erase_of_mem hm]; omega)
      fun C hC => no C (hC.trans (by simp))
    refine ⟨l ++ [m], ?_, fun i => ?_, ?_⟩
    · rw [List.nodup_append_comm]
      exact List.nodup_cons.2 ⟨by simp [mem], by simpa⟩
    · by_cases q : i = m <;> simp [mem, q, hm]
    · rw [run_append, e]
      have bad : ¬ accuse acc m {i | i ∉ A.erase m} := fun k => k j hj (by
        by_cases q : j ∈ A
        · simp [out q]
        · simp [q])
      ext i
      change (i ∉ A.erase m ∧ (i = m → accuse acc m {i | i ∉ A.erase m})) ↔ i ∉ A
      by_cases q : i = m
      · subst q; simp only [bad, hm, imp_false, not_true, and_false]
      · simp [q]

/-- MAIN 8. Every order of speaking leaves a verdict iff every party, together with those it accuses, contains a circle. -/
theorem every_order_iff [Finite N] (acc : N → N → Prop) :
    (∀ l, Turn l → Fixed (accuse acc) (run (accuse acc) l univ)) ↔
      ∀ i, ∃ C, Circle acc C ∧ C ⊆ {j | j = i ∨ acc i j} := by
  have := Fintype.ofFinite N
  constructor
  · intro h i
    by_contra no
    push Not at no
    obtain ⟨l, nd, mem, e⟩ := all_faulted (acc := acc) _ (Finset.univ.filter fun j => j = i ∨ acc i j) rfl
      fun C hC k => no C k fun j hj => by simpa using hC hj
    let m := (Finset.univ.filter fun j => ¬ (j = i ∨ acc i j)).toList
    have T : Turn (l ++ m) := by
      refine ⟨List.Nodup.append nd (Finset.nodup_toList _) fun j a b => ?_, fun j => ?_⟩
      · rw [mem] at a; simp [m] at a b; tauto
      · rw [List.mem_append, mem]; simp only [m, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Classical.em _
    have out : ∀ j, (j = i ∨ acc i j) → j ∉ run (accuse acc) (l ++ m) univ := fun j hj k => by
      rw [run_append, e] at k
      have := run_sub m _ k
      simp at this; tauto
    exact out i (.inl rfl) ((h _ T i).2 fun j hj => out j (.inr hj))
  · intro h l hl
    refine (hindsight (accuse_opposed acc) hl).2 fun i hi k => ?_
    obtain ⟨C, hC, sub⟩ := h i
    obtain ⟨m, hm⟩ := hC.1
    obtain ⟨w, wc, hw⟩ := circle_clears hC l univ hl.1 ⟨m, hm, hl.2 m⟩ fun _ _ _ => trivial
    rcases sub wc with rfl | a
    exacts [hi hw, k w a hw]

/-- Two who accuse each other: a verdict in every order, against whoever spoke first. -/
theorem first_at_fault (i : Bool) : run (accuse fun i j => j = !i) [i, !i] univ = {!i} := by
  ext k; cases i <;> cases k <;> simp [run, step, accuse]

/-- `0` accuses `1`, who accuses `2`: a verdict in one order and none in another. -/
theorem some_order : let acc : Fin 3 → Fin 3 → Prop := fun i j => j.val = i.val + 1
    Fixed (accuse acc) (run (accuse acc) [2, 1, 0] univ) ∧ ¬ Fixed (accuse acc) (run (accuse acc) [0, 1, 2] univ) := by
  intro acc
  have e1 : run (accuse acc) [2, 1, 0] univ = {0, 2} := by
    ext k; fin_cases k <;> simp [run, step, accuse, acc, Fin.forall_fin_succ]
  have e2 : run (accuse acc) [0, 1, 2] univ = {2} := by
    ext k; fin_cases k <;> simp [run, step, accuse, acc, Fin.forall_fin_succ]
  rw [e1, e2]
  constructor
  · intro i; fin_cases i <;> simp [accuse, acc, Fin.forall_fin_succ]
  · intro h; have := h 0; simp [accuse, acc, Fin.forall_fin_succ] at this

/-! ### Speaking again: one may be cleared as well as faulted -/

def again (c : N → Set N → Prop) (X : Set N) (i : N) : Set N := {j | (j ≠ i ∧ j ∈ X) ∨ (j = i ∧ c i X)}
/-- `Y` can come about from `X` by parties speaking again, in some order, as often as they like. -/
def Leads (c : N → Set N → Prop) (X Y : Set N) : Prop := ∃ l : List N, l.foldl (again c) X = Y
theorem Leads.trans {X Y Z : Set N} (h : Leads c X Y) (k : Leads c Y Z) : Leads c X Z := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨m, rfl⟩ := k; exact ⟨l ++ m, List.foldl_append⟩

/-- MAIN 9. Two camps, each speaking only of the other and against it: from any state whatever some further
speaking leads to a verdict. -/
theorem two_camps [Finite N] (op : Opposed c) (κ : N → Bool)
    (look : ∀ i X Y, (∀ j, κ j ≠ κ i → (j ∈ X ↔ j ∈ Y)) → (c i X ↔ c i Y)) (X : Set N) :
    ∃ Y, Leads c X Y ∧ Fixed c Y := by
  have := Fintype.ofFinite N
  -- the camp `true` speaks once more, all of it
  have block : ∀ (l : List N), (∀ i ∈ l, κ i = true) → ∀ Z,
      l.foldl (again c) Z = {j | (j ∉ l ∧ j ∈ Z) ∨ (j ∈ l ∧ c j Z)} := fun l => by
    induction l with
    | nil => intro _ Z; simp
    | cons a t ih =>
      intro h Z
      rw [List.foldl_cons, ih fun i hi => h i (by simp [hi])]
      have same : ∀ j, κ j = true → (c j (again c Z a) ↔ c j Z) := fun j hj => look j _ _ fun k hk => by
        have : k ≠ a := by rintro rfl; exact hk ((h k (by simp)).trans hj.symm)
        simp [again, this]
      ext j
      by_cases ht : j ∈ t
      · simp [ht, same j (h j (by simp [ht]))]
      · by_cases e : j = a
        · subst e; simp [ht, again]
        · simp [ht, again, e]
  let F : Set N → Set N := fun Z => {j | (κ j = false ∧ j ∈ Z) ∨ (κ j = true ∧ c j Z)}
  have hF : ∀ Z, Leads c Z (F Z) := fun Z => ⟨(Finset.univ.filter fun j => κ j = true).toList, by
    rw [block _ (by simp)]; ext j; simp [F]⟩
  have F0 : ∀ Z j, κ j = false → (j ∈ F Z ↔ j ∈ Z) := fun Z j h => by simp [F, h]
  have F1 : ∀ Z j, κ j = true → (j ∈ F Z ↔ c j (F Z)) := fun Z j h => by
    rw [look j (F Z) Z fun k hk => F0 Z k (by rw [h] at hk; simpa using hk)]; simp [F, h]
  let B : Set N → Set N := fun Z => {j | κ j = false ∧ j ∈ Z}
  let P : Set (Set N) := {Z | Leads c X Z ∧ ∀ j, κ j = true → (j ∈ Z ↔ c j Z)}
  obtain ⟨Z, hZ, mn⟩ := (Set.toFinite P).exists_minimalFor (fun Z => (B Z).ncard) P ⟨F X, hF X, F1 X⟩
  have ok : ∀ b, κ b = false → b ∈ Z → c b Z := fun b hb bZ => by
    by_contra k
    have l1 : Leads c X (F (again c Z b)) := (hZ.1.trans ⟨[b], rfl⟩).trans (hF _)
    have sub : B (F (again c Z b)) ⊂ B Z := by
      refine ⟨fun j hj => ⟨hj.1, ?_⟩, fun h => ?_⟩
      · rcases (F0 _ j hj.1).1 hj.2 with h | h
        exacts [h.2, h.1 ▸ bZ]
      · rcases (F0 _ b hb).1 (h ⟨hb, bZ⟩).2 with h | h
        exacts [h.1 rfl, k h.2]
    have lt := Set.ncard_lt_ncard sub
    have := mn ⟨l1, F1 _⟩ lt.le
    simp only at this; omega
  let Q : Set (Set N) := {Z | Z ∈ P ∧ ∀ b, κ b = false → b ∈ Z → c b Z}
  obtain ⟨Y, hY, mx⟩ := (Set.toFinite Q).exists_maximalFor (fun Z => (B Z).ncard) Q ⟨Z, hZ, ok⟩
  refine ⟨Y, hY.1.1, fun b => ?_⟩
  cases hb : κ b
  swap
  · exact hY.1.2 b hb
  refine ⟨hY.2 b hb, fun k => by_contra fun bY => ?_⟩
  have l1 : Leads c X (F (again c Y b)) := (hY.1.1.trans ⟨[b], rfl⟩).trans (hF _)
  have up : ∀ j, κ j = false → j ∈ Y → j ∈ F (again c Y b) := fun j hj h =>
    (F0 _ j hj).2 (.inl ⟨fun e => bY (e ▸ h), h⟩)
  have bin : b ∈ F (again c Y b) := (F0 _ b hb).2 (.inr ⟨rfl, k⟩)
  -- the first camp has lost ground, so what the second camp said still holds
  have down : ∀ j, κ j = true → j ∈ F (again c Y b) → j ∈ Y := fun j hj h => by
    refine (hY.1.2 j hj).2 ?_
    have h' := (F1 _ j hj).1 h
    have h'' := op j (Y ∩ F (again c Y b)) _ inter_subset_right h'
    exact (look j (Y ∩ F (again c Y b)) Y fun i hi => ⟨fun q => q.1, fun q => ⟨q, up i (by rw [hj] at hi; simpa using hi) q⟩⟩).1 h''
  have keep : ∀ j, κ j = false → c j Y → c j (F (again c Y b)) := fun j hj h => by
    have h'' := op j (Y ∩ F (again c Y b)) _ inter_subset_left h
    exact (look j (Y ∩ F (again c Y b)) (F (again c Y b)) fun i hi => ⟨fun q => q.2, fun q => ⟨down i (by rw [hj] at hi; simpa using hi) q, q⟩⟩).1 h''
  have inQ : F (again c Y b) ∈ Q := by
    refine ⟨⟨l1, F1 _⟩, fun j hj h => keep j hj ?_⟩
    rcases (F0 _ j hj).1 h with h | h
    exacts [hY.2 j hj h.2, h.1 ▸ k]
  have sub : B Y ⊂ B (F (again c Y b)) :=
    ⟨fun j hj => ⟨hj.1, up j hj.1 hj.2⟩, fun h => bY (h ⟨hb, bin⟩).2⟩
  have lt := Set.ncard_lt_ncard sub
  have := mx inQ lt.le
  simp only at this; omega

/-- Without camps speaking can lose a verdict for good. `0` and `1` accuse each other, `2` accuses `0` and itself:
the one verdict clears `0`; once `0` has spoken first, no further speaking ever leads there. -/
theorem trap : let acc : Fin 3 → Fin 3 → Prop := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j ≠ 1)
    (∀ X, Fixed (accuse acc) X ↔ X = {0}) ∧ ∀ Y, Leads (accuse acc) (step (accuse acc) univ 0) Y → ¬ Fixed (accuse acc) Y := by
  intro acc
  have a : ∀ X, Fixed (accuse acc) X ↔ X = {0} := fun X => by
    simp only [Fixed, accuse, acc, Set.ext_iff, Fin.forall_fin_succ, mem_singleton_iff]
    by_cases h0 : (0 : Fin 3) ∈ X <;> by_cases h1 : (1 : Fin 3) ∈ X <;> by_cases h2 : (2 : Fin 3) ∈ X <;>
      simp [h0, h1, h2]
  refine ⟨a, ?_⟩
  have inv : ∀ (l : List (Fin 3)) X, 0 ∉ X → 1 ∈ X → 0 ∉ l.foldl (again (accuse acc)) X := fun l => by
    induction l with
    | nil => exact fun X h _ => h
    | cons i t ih =>
      intro X h0 h1
      refine ih _ ?_ ?_
      · rintro (h | ⟨rfl, h⟩)
        exacts [h0 h.2, h 1 (by simp [acc]) h1]
      · by_cases e : 1 = i
        · subst e; refine .inr ⟨rfl, fun j hj => ?_⟩
          have : j = 0 := by simpa [acc] using hj
          exact this ▸ h0
        · exact .inl ⟨e, h1⟩
  rintro Y ⟨l, rfl⟩ h
  refine inv l _ ?_ ?_ (by rw [(a _).1 h]; rfl)
  · rintro ⟨_, h⟩; exact h rfl 1 (by simp [acc]) trivial
  · exact ⟨trivial, by simp⟩

/-! ## 5. A question with one right answer at every moment that no answer settles -/

/-- `q` has the same standing however the record goes on. -/
def Settled {A : Type} (q : List A → Prop) (R : List A) : Prop := ∀ S, q (R ++ S) ↔ q R
/-- "Has anybody answered?" Any answer settles it, a wrong one too. -/
theorem anybody {A : Type} (R : List A) (a : A) : Settled (fun R => R ≠ []) (R ++ [a]) ∧ (R ++ [a] ≠ []) := by
  simp [Settled]
/-- "How many answers has this question had?" Always one right answer; what is right when given is wrong once given;
what is right once given is wrong after the next; so no right answer is ever settled. -/
theorem how_many (R : List ℕ) : (∃! n, R.length = n) ∧
    (∀ a, R.length = a → (R ++ [a]).length ≠ a) ∧
    (∀ a b, (R ++ [a]).length = a → (R ++ [a] ++ [b]).length ≠ a) ∧
    ∀ n, R.length = n → ¬ Settled (fun R : List ℕ => R.length = n) R := by
  refine ⟨⟨_, rfl, fun _ h => h.symm⟩, fun a h => by simp; omega, fun a b h => by simp at h ⊢; omega, ?_⟩
  rintro n h s
  have := (s [0]).2 h
  simp at this; omega
end G3
#print axioms G3.outside
#print axioms G3.wf_unique
#print axioms G3.definite_iff
#print axioms G3.never_none_iff
#print axioms G3.acc_verdict
#print axioms G3.acc_antichain
#print axioms G3.self_accuser
#print axioms G3.ring_iff
#print axioms G3.accuse_each_other
#print axioms G3.price
#print axioms G3.no_self_vindication
#print axioms G3.truth_keeps
#print axioms G3.truth_opens
#print axioms G3.join_iff
#print axioms G3.old_eq
#print axioms G3.newcomer_removes_iff
#print axioms G3.quiet
#print axioms G3.accusing_others
#print axioms G3.sacrifice
#print axioms G3.settle_free
#print axioms G3.chorus
#print axioms G3.any_verdict_can_be_settled
#print axioms G3.verdict_fixed
#print axioms G3.run_sub
#print axioms G3.run_keep
#print axioms G3.cleared_rightly
#print axioms G3.hindsight
#print axioms G3.run_append
#print axioms G3.every_verdict_has_an_order
#print axioms G3.support_one
#print axioms G3.vouch
#print axioms G3.accuse_opposed
#print axioms G3.accuse_verdict
#print axioms G3.circle_clears
#print axioms G3.all_faulted
#print axioms G3.every_order_iff
#print axioms G3.first_at_fault
#print axioms G3.some_order
#print axioms G3.Leads.trans
#print axioms G3.two_camps
#print axioms G3.trap
#print axioms G3.anybody
#print axioms G3.how_many
