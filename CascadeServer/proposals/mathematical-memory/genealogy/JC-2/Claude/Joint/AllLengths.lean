import Withdrawals
/-! Verifier: the authors' open problem `all_lengths`, for finitely many deeds yes; for infinitely many no. -/
set_option autoImplicit false
open Fair
namespace VG.One
open G1
variable {G H S Y : Type*} [Group G] [MulAction G H] [MulAction G S] [MulAction G Y]

theorem good_down {A : H → List S → Set Y} {E : Setoid H} (n : ℕ) :
    ∀ {l : List S} {h : H} {y : Y}, Good G A E (n + 1) l h y → Good G A E n l h y := by
  induction n with
  | zero => exact fun k => k.1
  | succ n ih => exact fun k => ⟨k.1, fun x => (k.2 x).imp ih fun ⟨a, z, b, c⟩ => ⟨a, z, ih b, c⟩⟩

theorem good_le {A : H → List S → Set Y} {E : Setoid H} {n m : ℕ} (h' : n ≤ m) {l : List S} {h : H} {y : Y}
    (k : Good G A E m l h y) : Good G A E n l h y := by
  induction m, h' using Nat.le_induction with
  | base => exact k
  | succ m _ ih => exact ih (good_down m k)

/-- Finitely many deeds: one that is good for every length, if there is one for each. -/
theorem uniform [Finite Y] {A : H → List S → Set Y} {E : Setoid H} {l : List S} {h : H} {P : Y → Prop}
    (k : ∀ n, ∃ z, Good G A E n l h z ∧ P z) : ∃ z, (∀ n, Good G A E n l h z) ∧ P z := by
  choose z hz using k
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber z
  have hy : (z ⁻¹' {y}).Infinite := Set.infinite_coe_iff.1 hy
  have big : ∀ n, ∃ m, n ≤ m ∧ z m = y := fun n => by
    obtain ⟨m, hm, l⟩ := hy.exists_gt n; exact ⟨m, l.le, hm⟩
  refine ⟨y, fun n => ?_, ?_⟩
  · obtain ⟨m, hm, e⟩ := big n; exact good_le hm (e ▸ (hz m).1)
  · obtain ⟨m, _, e⟩ := big 0; exact e ▸ (hz m).2

theorem forever_step [Finite Y] {A : H → List S → Set Y} {E : Setoid H} {l : List S} {h : H} {y : Y}
    (k : ∀ n, Good G A E n l h y) (x : S) : (∀ n, Good G A E n (x :: l) h y) ∨
      ((∀ h', E h' h → y ∉ A h' (x :: l)) ∧ ∃ z, (∀ n, Good G A E n (x :: l) h z) ∧ Fix G E h (x :: l) z) := by
  by_cases q : ∀ n, Good G A E n (x :: l) h y
  · exact .inl q
  push Not at q
  obtain ⟨n₀, q⟩ := q
  have r : ∀ n, n₀ ≤ n → _ := fun n hn => ((k (n + 1)).2 x).resolve_left fun w => q (good_le hn w)
  refine .inr ⟨(r n₀ le_rfl).1, uniform fun n => ?_⟩
  obtain ⟨-, z, b, c⟩ := r (max n₀ n) (le_max_left _ _)
  exact ⟨z, good_le (le_max_right _ _) b, c⟩

/-- **`all_lengths`**, the authors' next problem, and its converse. -/
theorem all_lengths [Finite Y] {A : H → List S → Set Y} (hA : MovesT G A) {E : Setoid H} (hE : Inv G E) :
    (∀ n, Linked G A E n) ↔ ∃ f : H → List S → Y, (∀ h h', E h h' → f h = f h') ∧
      (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧ (∀ h l, f h l ∈ A h l) ∧ Keeps A f := by
  classical
  refine ⟨fun k => ?_, fun ⟨f, h1, h2, h3, h4⟩ n => ⟨f, h1, h2, fun h l _ => h3 h l, fun h l x _ => h4 h l x⟩⟩
  rcases isEmpty_or_nonempty H with hH | ⟨⟨a⟩⟩
  · exact ⟨fun h => hH.elim h, fun h => hH.elim h, fun _ h => hH.elim h, fun h => hH.elim h, fun h => hH.elim h⟩
  let P : List S → H → Y → Prop := fun l h y => ∀ n, Good G A E n l h y
  have Pm : ∀ (g : G) {l h y}, P l h y → P (g • l) (g • h) (g • y) := fun g _ _ _ q n => good_move hA hE g n (q n)
  have Pr : ∀ {h h'}, E h h' → ∀ {l y}, P l h y → P l h' y := fun e _ _ q n => good_rec hE e n (q n)
  have start : ∀ h, ∃ y, P [] h y ∧ Fix G E h ([] : List S) y := fun h => uniform fun n => (linked_iff hA hE n).1 (k n) h
  have : Nonempty Y := ⟨(start a).choose⟩
  obtain ⟨s, s1, s2, s3⟩ := (select (G := G) (B := fun h => {y | P [] h y}) (fun g h y q => Pm g q) hE).2 fun h => by
    obtain ⟨y, q, w⟩ := start h
    exact ⟨y, fun h' e => Pr (E.symm e) q, fun g e => w g e rfl⟩
  let B : H → List S → Set (Option Y) := fun h l => {o | (∃ z, o = some z ∧ P l h z) ∨ (o = none ∧ ¬ ∃ z, P l h z ∧ Fix G E h l z)}
  have hB : MovesT G B := by
    rintro g h l o (⟨z, rfl, q⟩ | ⟨rfl, q⟩)
    · exact .inl ⟨g • z, rfl, Pm g q⟩
    · refine .inr ⟨rfl, ?_⟩
      rintro ⟨z, a, b⟩
      have a' := Pm g⁻¹ a; have b' := fix_move hE g⁻¹ b
      rw [inv_smul_smul, inv_smul_smul] at a' b'
      exact q ⟨_, a', b'⟩
  obtain ⟨c, c1, c2, c3⟩ := (supports_iff hB hE).2 fun h l => by
    by_cases q : ∃ z, P l h z ∧ Fix G E h l z
    · obtain ⟨z, a, b⟩ := q
      exact ⟨some z, fun h' e => .inl ⟨z, rfl, Pr (E.symm e) a⟩, fun g e el => congrArg some (b g e el)⟩
    · refine ⟨none, fun h' e => .inr ⟨rfl, ?_⟩, fun _ _ _ => rfl⟩
      rintro ⟨z, a, b⟩
      exact q ⟨z, Pr e a, fun g w => b g (E.trans (E.trans (hE g _ _ e) w) (E.symm e))⟩
  let f : H → List S → Y := fun h l => List.rec (s h) (fun x l y => if P (x :: l) h y then y else (c h (x :: l)).getD y) l
  have f1 : ∀ h x l, f h (x :: l) = if P (x :: l) h (f h l) then f h l else (c h (x :: l)).getD (f h l) := fun _ _ _ => rfl
  have inv : ∀ h l, P l h (f h l) := by
    intro h l
    induction l with
    | nil => exact s3 h
    | cons x l ih =>
      rw [f1]; split
      · assumption
      next no =>
        rcases forever_step ih x with q | ⟨-, q⟩
        · exact absurd q no
        · rcases c3 h (x :: l) with ⟨z, a, b⟩ | ⟨-, b⟩
          · rw [a]; exact b
          · exact absurd q b
  refine ⟨f, fun h h' e => funext fun l => ?_, fun g h l => ?_, fun h l => (inv h l 0) h (E.refl _), fun h l x q => ?_⟩
  · induction l with
    | nil => exact s1 _ _ e
    | cons x l ih => rw [f1, f1, ih, c1 _ _ e]; exact if_congr ⟨Pr e, Pr (E.symm e)⟩ rfl rfl
  · induction l with
    | nil => exact s2 g h
    | cons x l ih =>
      rw [smul_cons', f1, f1, ih, ← smul_cons', c2]
      have : P (g • (x :: l)) (g • h) (g • f h l) ↔ P (x :: l) h (f h l) :=
        ⟨fun q => by have := Pm g⁻¹ q; simpa only [inv_smul_smul] using this, Pm g⟩
      simp only [this]
      split
      · rfl
      · cases c h (x :: l) <;> rfl
  · rcases forever_step (inv h l) x with w | ⟨w, -⟩
    · rw [f1, ite_eq_left w]
    · exact absurd q (w h (E.refl _))

/-- Infinitely many deeds: every bounded length works and no single policy does. No symmetries, two histories, one kind of withdrawal. -/
def late (h : Bool) (l : List Unit) : Set ℕ := {y | l.length ≤ y ∨ (l.length = y + 1 ∧ h = true)}
theorem infinite_fails : (∀ n, ∃ f : List Unit → ℕ, (∀ h l, l.length ≤ n → f l ∈ late h l) ∧
      ∀ h l x, l.length < n → f l ∈ late h (x :: l) → f (x :: l) = f l) ∧
    ¬ ∃ f : List Unit → ℕ, (∀ h l, f l ∈ late h l) ∧ ∀ h l x, f l ∈ late h (x :: l) → f (x :: l) = f l := by
  refine ⟨fun n => ⟨fun _ => n, fun h l hl => .inl hl, fun _ _ _ _ _ => rfl⟩, ?_⟩
  rintro ⟨f, h1, h2⟩
  have const : ∀ k, k ≤ f [] + 1 → f (List.replicate k ()) = f [] := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      rw [List.replicate_succ, h2 true _ () ?_, i]
      rw [i]; simp only [late, Set.mem_ofPred_eq, List.length_cons, List.length_replicate, and_true]; omega
  have := h1 false (List.replicate (f [] + 1) ())
  rw [const _ le_rfl] at this
  simp [late] at this
end VG.One
#print axioms VG.One.all_lengths
#print axioms VG.One.infinite_fails
