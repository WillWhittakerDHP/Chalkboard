import VG3
import CascadeMemory.Support.Conflicts.StandingEntries
/-! Verifier: the authors' next problem. Without an odd ring, speaking again always can reach a verdict. -/
set_option autoImplicit false
namespace VG.Three
open G3 Set Classical
variable {N : Type}

/-- `n` steps of accusation lead from `i` to `j`. -/
def Walk (acc : N → N → Prop) : ℕ → N → N → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, Walk acc n i k ∧ acc k j

theorem Walk.append {acc : N → N → Prop} {n m : ℕ} {i j k : N} (h : Walk acc n i j) (h' : Walk acc m j k) : Walk acc (n + m) i k := by
  induction m generalizing k with
  | zero => obtain rfl : j = k := h'; exact h
  | succ m ih => obtain ⟨l, a, b⟩ := h'; exact ⟨l, ih a, b⟩

theorem Walk.fn {acc : N → N → Prop} {n : ℕ} {i j : N} (h : Walk acc n i j) :
    ∃ g : ℕ → N, g 0 = i ∧ g n = j ∧ ∀ k < n, acc (g k) (g (k + 1)) := by
  induction n generalizing j with
  | zero => exact ⟨fun _ => i, rfl, h, by simp⟩
  | succ n ih =>
    obtain ⟨l, a, b⟩ := h
    obtain ⟨g, g0, gn, gs⟩ := ih a
    refine ⟨fun k => if k ≤ n then g k else j, by simp [g0], by simp, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · simpa [hk.le, Nat.succ_le_of_lt hk] using gs k hk
    · simpa [gn] using b

/-- No odd ring, in the authors' words. -/
def NoOdd (acc : N → N → Prop) : Prop := ∀ (n : ℕ) (f : ℕ → N), Odd n → (∀ k, acc (f k) (f (k + 1))) → f n ≠ f 0

theorem no_odd_walk {acc : N → N → Prop} (h : NoOdd acc) {n : ℕ} {i : N} (w : Walk acc n i i) : Even n := by
  by_contra o
  rw [Nat.not_even_iff_odd] at o
  obtain ⟨g, g0, gn, gs⟩ := w.fn
  have pos := o.pos
  refine h n (fun k => g (k % n)) o (fun k => ?_) (by simp)
  have lt := Nat.mod_lt k pos
  change acc (g (k % n)) (g ((k + 1) % n))
  rw [Nat.add_mod_eq_ite]
  rcases Nat.lt_or_ge (k % n + 1) n with l | l
  · have e : (k + 1) % n = k % n + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt l]
    rw [← Nat.add_mod_eq_ite, e]; exact gs _ lt
  · have e : k % n + 1 = n := by omega
    have e' : (k + 1) % n = 0 := by
      rw [← Nat.mod_add_mod, e, Nat.mod_self]
    rw [← Nat.add_mod_eq_ite, e', g0, ← gn]
    have := gs _ lt; rwa [e] at this

def Reach (acc : N → N → Prop) (i j : N) : Prop := ∃ n, Walk acc n i j

/-- One more group of mutually reachable parties can be brought into agreement. -/
theorem extend [Finite N] {acc : N → N → Prop} (h : NoOdd acc) (D : Set N) (cl : ∀ i ∈ D, ∀ j, acc i j → j ∈ D)
    (X : Set N) (fx : ∀ i ∈ D, i ∈ X ↔ accuse acc i X) (ne : ∃ i, i ∉ D) :
    ∃ D' : Set N, D ⊂ D' ∧ (∀ i ∈ D', ∀ j, acc i j → j ∈ D') ∧ ∃ Y, Leads (accuse acc) X Y ∧ ∀ i ∈ D', i ∈ Y ↔ accuse acc i Y := by
  let C : N → Set N := fun i => {j | j ∉ D ∧ Reach acc i j}
  obtain ⟨b, hb, mn⟩ := (Set.toFinite {i | i ∉ D}).exists_minimalFor (fun i => (C i).ncard) _ ne
  have step' : ∀ {i j}, i ∈ C b → acc i j → j ∉ D → j ∈ C b := fun ⟨_, n, w⟩ a hj => ⟨hj, n + 1, _, w, a⟩
  have back : ∀ {j}, j ∈ C b → Reach acc j b := fun {j} hj => by
    have sub : C j ⊆ C b := fun k ⟨hk, m, w⟩ => by obtain ⟨n, w'⟩ := hj.2; exact ⟨hk, _, w'.append w⟩
    have e := Set.eq_of_subset_of_ncard_le sub (mn hj.1 (Set.ncard_le_ncard sub))
    have : b ∈ C j := e ▸ ⟨hb, 0, rfl⟩
    exact this.2
  let κ : N → Bool := fun j => decide (∃ n, Even n ∧ Walk acc n b j)
  have col : ∀ {i j}, i ∈ C b → j ∈ C b → acc i j → κ j ≠ κ i := fun {i j} hi hj a => by
    obtain ⟨p, wp⟩ := back hj
    by_cases k : ∃ n, Even n ∧ Walk acc n b i
    · have : ¬ ∃ n, Even n ∧ Walk acc n b j := by
        rintro ⟨m, em, wm⟩
        obtain ⟨n, en, wn⟩ := k
        have e1 := no_odd_walk h (wm.append wp)
        have e2 := no_odd_walk h (Walk.append (n := n + 1) ⟨i, wn, a⟩ wp)
        rw [Nat.even_iff] at *; omega
      simp only [κ, k, this, decide_true, decide_false]; decide
    · obtain ⟨n, wn⟩ := hi.2
      have on : ¬ Even n := fun e => k ⟨n, e, wn⟩
      have : ∃ n, Even n ∧ Walk acc n b j := ⟨n + 1, by rw [Nat.even_iff] at *; omega, i, wn, a⟩
      simp only [κ, k, this, decide_true, decide_false]; decide
  -- outside the group nobody moves
  let c' : N → Set N → Prop := fun i Z => if i ∈ C b then ∀ j, acc i j → (j ∈ C b → j ∉ Z) ∧ (j ∈ D → j ∉ X) else i ∈ X
  have op : Opposed c' := fun i U V s k => by
    by_cases hi : i ∈ C b
    · simp only [c', hi, ite_true] at k ⊢; exact fun j a => ⟨fun q m => (k j a).1 q (s m), (k j a).2⟩
    · simpa only [c', hi, ite_false] using k
  obtain ⟨Y, ⟨l, hl⟩, fY⟩ := two_camps op κ (fun i U V e => by
    by_cases hi : i ∈ C b
    · simp only [c', hi, ite_true]
      refine forall_congr' fun j => forall_congr' fun a => and_congr_left' (forall_congr' fun q => ?_)
      rw [e j (col hi q a)]
    · simp only [c', hi, ite_false]) X
  have same : ∀ Z : Set N, (∀ i, i ∉ C b → (i ∈ Z ↔ i ∈ X)) → ∀ i ∈ C b, (c' i Z ↔ accuse acc i Z) := fun Z e i hi => by
    simp only [c', hi, ite_true, accuse]
    refine forall_congr' fun j => forall_congr' fun a => ?_
    by_cases hj : j ∈ D
    · have : j ∉ C b := fun q => q.1 hj
      simp [hj, this, e j this]
    · simp [hj, step' hi a hj]
  have offY : ∀ i, i ∉ C b → (i ∈ Y ↔ i ∈ X) := fun i hi => by
    have := fY i; simpa only [c', hi, ite_false] using this
  have lead : ∀ l : List N, ∀ Z : Set N, (∀ i, i ∉ C b → (i ∈ Z ↔ i ∈ X)) →
      l.foldl (again c') Z = (l.filter (fun i => decide (i ∈ C b))).foldl (again (accuse acc)) Z := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons a t ih =>
      intro Z e
      by_cases ha : a ∈ C b
      · have s : again c' Z a = again (accuse acc) Z a := by
          ext j; simp only [again, mem_ofPred_eq, same Z e a ha]
        rw [List.filter_cons_of_pos (by simpa using ha), List.foldl_cons, List.foldl_cons, ← s]
        refine ih _ fun i hi => ?_
        have : i ≠ a := by rintro rfl; exact hi ha
        simp [again, this, e i hi]
      · have s : again c' Z a = Z := by
          ext j
          by_cases q : j = a
          · subst q; simp [again, c', ha, e j ha]
          · simp [again, q]
        rw [List.filter_cons_of_neg (by simpa using ha), List.foldl_cons, s]; exact ih Z e
  refine ⟨D ∪ C b, ⟨subset_union_left, fun s => hb (s (.inr ⟨hb, 0, rfl⟩))⟩, ?_, Y, ⟨_, by rw [← lead l X fun _ _ => Iff.rfl]; exact hl⟩, ?_⟩
  · rintro i (hi | hi) j a
    · exact .inl (cl i hi j a)
    · by_cases hj : j ∈ D
      exacts [.inl hj, .inr (step' hi a hj)]
  · rintro i (hi | hi)
    · rw [offY i fun q => q.1 hi, fx i hi]
      refine forall_congr' fun j => forall_congr' fun a => ?_
      rw [offY j fun q => q.1 (cl i hi j a)]
    · rw [← same Y offY i hi]; exact fY i

/-- **The authors' next problem, solved: yes.** -/
theorem again_reaches (N : Type) [Finite N] (acc : N → N → Prop)
    (h : ∀ (n : ℕ) (f : ℕ → N), Odd n → (∀ k, acc (f k) (f (k + 1))) → f n ≠ f 0) :
    ∀ X, ∃ Y, Leads (accuse acc) X Y ∧ Fixed (accuse acc) Y := by
  have key : ∀ k (D : Set N), Dᶜ.ncard ≤ k → (∀ i ∈ D, ∀ j, acc i j → j ∈ D) → ∀ X : Set N, (∀ i ∈ D, i ∈ X ↔ accuse acc i X) →
      ∃ Y, Leads (accuse acc) X Y ∧ Fixed (accuse acc) Y := by
    intro k
    induction k with
    | zero =>
      intro D hk _ X fx
      have : Dᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (by omega)
      exact ⟨X, ⟨[], rfl⟩, fun i => fx i (by rw [compl_empty_iff.1 this]; trivial)⟩
    | succ k ih =>
      intro D hk cl X fx
      by_cases ne : ∃ i, i ∉ D
      · obtain ⟨D', lt, cl', Y, ld, fY⟩ := extend h D cl X fx ne
        have : D'ᶜ ⊂ Dᶜ := ⟨compl_subset_compl.2 lt.1, fun q => lt.2 (compl_subset_compl.1 q)⟩
        have := Set.ncard_lt_ncard this (Set.toFinite _)
        obtain ⟨Z, l2, f2⟩ := ih D' (by omega) cl' Y fY
        exact ⟨Z, ld.trans l2, f2⟩
      · push Not at ne
        exact ⟨X, ⟨[], rfl⟩, fun i => fx i (ne i)⟩
  exact fun X => key _ ∅ le_rfl (by simp) X (by simp)
end VG.Three
#print axioms VG.Three.again_reaches

/-! The corpus already has the case of one accusation after another. -/
theorem acc_is_stands {N W : Type} [Nonempty W] (acc : N → N → Prop) (r : N → Set W) (X : Set N) :
    G3.Verdict (G3.Acc acc r) X ↔ Cascade.Support.Conflicts.Stands {i | (r i).Nonempty} (fun j i => acc i j) X := G3.acc_verdict
/-- `G3.ring_iff` from `Cascade.Support.Conflicts.exists_stands_cycle_iff`. -/
example {W : Type} [Nonempty W] (n : ℕ) :
    (∃ X, G3.Verdict (G3.Acc (fun i j : ZMod (n + 1) => j = i + 1) fun _ => (Set.univ : Set W)) X) ↔ Even (n + 1) := by
  rw [← Cascade.Support.Conflicts.exists_stands_cycle_iff]
  simp [G3.acc_verdict, Cascade.Support.Conflicts.Stands]
/-- Without an odd ring there is a verdict (Richardson's theorem for finite graphs). -/
theorem richardson (N : Type) [Finite N] (acc : N → N → Prop) (h : VG.Three.NoOdd acc) : ∃ Y, G3.Fixed (G3.accuse acc) Y :=
  let ⟨Y, _, k⟩ := VG.Three.again_reaches N acc h ∅; ⟨Y, k⟩
#print axioms VG.Three.again_reaches
#print axioms acc_is_stands
#print axioms richardson
