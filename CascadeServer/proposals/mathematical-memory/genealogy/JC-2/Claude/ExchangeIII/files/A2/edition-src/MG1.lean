import Fair
import Z1
import CascadeMemory.Inquiry.Menus.CoarsestPartitions
/-!
Fair right action from a record, with withdrawals.  A record is taken up to recoding: the equivalence `E` "leaves the same record"
on histories `H`.  `A h t` is the set of deeds right at history `h` after the withdrawals `t`.
-/
set_option autoImplicit false
open Fair
namespace G1

/-! ## 1. The criterion with withdrawals -/
section Criterion
variable {G H T Y : Type*} [Group G] [MulAction G H] [MulAction G T] [MulAction G Y]

/-- The symmetries act on the record. -/
def Inv (G : Type*) {H : Type*} [Group G] [MulAction G H] (E : Setoid H) : Prop := ∀ (g : G) h h', E h h' → E (g • h) (g • h')
/-- Rightness moves with the symmetries. -/
def MovesT (G : Type*) {H T Y : Type*} [Group G] [MulAction G H] [MulAction G T] [MulAction G Y] (A : H → T → Set Y) : Prop :=
  ∀ (g : G) h t y, y ∈ A h t → g • y ∈ A (g • h) (g • t)
/-- Some policy sees only the record and what is withdrawn, is fair, and is always right. -/
def Supports (G : Type*) {H T Y : Type*} [Group G] [MulAction G H] [MulAction G T] [MulAction G Y] (A : H → T → Set Y) (E : Setoid H) : Prop :=
  ∃ f : H → T → Y, (∀ h h', E h h' → f h = f h') ∧ (∀ (g : G) h t, f (g • h) (g • t) = g • f h t) ∧ ∀ h t, f h t ∈ A h t
/-- The test: at each record and withdrawal one deed is right for every history behind the record, and is fixed by the
symmetries that fix both the record and the withdrawal. -/
def Passes (G : Type*) {H T Y : Type*} [Group G] [MulAction G H] [MulAction G T] [MulAction G Y] (A : H → T → Set Y) (E : Setoid H) : Prop :=
  ∀ h t, ∃ y, (∀ h', E h' h → y ∈ A h' t) ∧ ∀ g : G, E (g • h) h → g • t = t → g • y = y

/-- Selection on any `G`-set through an invariant equivalence: `Fair.record_iff`, the record being the class. -/
theorem select {K : Type*} [MulAction G K] {B : K → Set Y} (hB : Moves G B) {E : Setoid K} (hE : Inv G E) [Nonempty Y] :
    (∃ f : K → Y, (∀ k k', E k k' → f k = f k') ∧ (∀ (g : G) k, f (g • k) = g • f k) ∧ ∀ k, f k ∈ B k) ↔
      ∀ k, ∃ y, (∀ k', E k' k → y ∈ B k') ∧ ∀ g : G, E (g • k) k → g • y = y := by
  open scoped Pointwise in
  let ρ : K → Set K := fun k => {k' | E k' k}
  have hρ : ∀ (g : G) k, ρ (g • k) = g • ρ k := fun g k => by
    ext k'
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => by have := hE g⁻¹ _ _ h; rwa [inv_smul_smul] at this,
      fun h => by have := hE g _ _ h; rwa [smul_inv_smul] at this⟩
  have e : ∀ k k', ρ k = ρ k' ↔ E k k' := fun k k' =>
    ⟨fun h => by have : k ∈ ρ k := E.refl k
                 rw [h] at this; exact this,
     fun h => Set.ext fun x => ⟨fun hx => E.trans hx h, fun hx => E.trans hx (E.symm h)⟩⟩
  have := record_iff hB hρ
  simp only [FixedBy, ← hρ, e] at this
  exact this

theorem nonempty_of_test {A : H → T → Set Y} {E : Setoid H} (h : Passes G A E) (a : H) (t : T) : Nonempty Y := ⟨(h a t).choose⟩

/-- **The criterion with withdrawals.** -/
theorem supports_iff {A : H → T → Set Y} (hA : MovesT G A) {E : Setoid H} (hE : Inv G E) : Supports G A E ↔ Passes G A E := by
  rcases isEmpty_or_nonempty H with hH | ⟨⟨a⟩⟩
  · exact ⟨fun _ h => hH.elim h, fun _ => ⟨fun h => hH.elim h, fun h => hH.elim h, fun _ h => hH.elim h, fun h => hH.elim h⟩⟩
  rcases isEmpty_or_nonempty T with hT | ⟨⟨b⟩⟩
  · exact ⟨fun _ _ t => hT.elim t, fun _ => ⟨fun _ t => hT.elim t, fun _ _ _ => funext fun t => hT.elim t,
      fun _ _ t => hT.elim t, fun _ t => hT.elim t⟩⟩
  let E' : Setoid (H × T) := ⟨fun p q => E p.1 q.1 ∧ p.2 = q.2, fun p => ⟨E.refl _, rfl⟩, fun h => ⟨E.symm h.1, h.2.symm⟩,
    fun h h' => ⟨E.trans h.1 h'.1, h.2.trans h'.2⟩⟩
  have hE' : Inv G E' := fun g p q h => ⟨hE g _ _ h.1, congrArg (g • ·) h.2⟩
  have hB : Moves G (fun p : H × T => A p.1 p.2) := fun g p y h => hA g p.1 p.2 y h
  constructor
  · rintro ⟨f, h1, h2, h3⟩ h t
    exact ⟨f h t, fun h' e => h1 h' h e ▸ h3 h' t, fun g e et => by
      have := h2 g h t; rw [et, h1 _ _ e] at this; exact this.symm⟩
  · intro h
    have : Nonempty Y := nonempty_of_test h a b
    obtain ⟨f, h1, h2, h3⟩ := (select hB hE').2 fun p => by
      obtain ⟨y, hy, hf⟩ := h p.1 p.2
      exact ⟨y, fun q hq => by have := hy q.1 hq.1; rw [← hq.2] at this; exact this, fun g hg => hf g hg.1 hg.2⟩
    exact ⟨fun h t => f (h, t), fun h h' e => funext fun t => h1 _ _ ⟨e, rfl⟩, fun g h t => h2 g (h, t), fun h t => h3 (h, t)⟩

/-- The least record on which the symmetries act that keeps no more than `D`. -/
def close (G : Type*) {H : Type*} [Group G] [MulAction G H] (D : Setoid H) : Setoid H := sInf {E | Inv G E ∧ D ≤ E}
theorem close_inv (D : Setoid H) : Inv G (close G D) := fun g h h' k => by
  rw [close, Setoid.sInf_def] at *
  simp only [sInf_apply, iInf_apply, iInf_Prop_eq] at *
  rintro ⟨_, E, hE, rfl⟩
  exact hE.1 g h h' (k ⟨_, E, hE, rfl⟩)
theorem le_close (D : Setoid H) : D ≤ close G D := le_sInf fun _ h => h.2
/-- A record on which the symmetries need not act (it may name the first source in the alphabet, say): test its closure. -/
theorem any_record_iff {A : H → T → Set Y} (hA : MovesT G A) (D : Setoid H) : Supports G A D ↔ Passes G A (close G D) := by
  rw [← supports_iff hA (close_inv D)]
  constructor
  · rintro ⟨f, h1, h2, h3⟩
    refine ⟨f, fun h h' e => ?_, h2, h3⟩
    have : close G D ≤ Setoid.ker f := sInf_le ⟨fun g h h' e => funext fun t => by
      have := h2 g h (g⁻¹ • t); have := h2 g h' (g⁻¹ • t); rw [smul_inv_smul] at *
      simp_all [Setoid.ker_def], fun h h' e => h1 h h' e⟩
    exact this e
  · rintro ⟨f, h1, h2⟩
    exact ⟨f, fun h h' e => h1 h h' (le_close D e), h2⟩

/-- A finer record on which the symmetries act still passes. -/
theorem passes_mono {A : H → T → Set Y} {E F : Setoid H} (h : E ≤ F) (p : Passes G A F) : Passes G A E := fun a t => by
  obtain ⟨y, h1, h2⟩ := p a t
  exact ⟨y, fun h' e => h1 h' (h e), fun g e => h2 g (h e)⟩

/-- Seeing more of the withdrawals (their order, say) never hurts. -/
theorem passes_pull {T' : Type*} [MulAction G T'] (π : T' → T) (hπ : ∀ (g : G) t, π (g • t) = g • π t) {A : H → T → Set Y} {E : Setoid H}
    (p : Passes G A E) : Passes G (fun h t => A h (π t)) E := fun h t => by
  obtain ⟨y, h1, h2⟩ := p h (π t)
  exact ⟨y, h1, fun g e et => h2 g e (by rw [← hπ, et])⟩

/-! ### The coarsest record -/
/-- The verdict record: for every withdrawal and deed, whether the deed is right. -/
def verdicts (A : H → T → Set Y) : Setoid H := Setoid.ker A
theorem verdicts_inv {A : H → T → Set Y} (hA : MovesT G A) : Inv G (verdicts A) := by
  have key : ∀ (g : G) h h', A h = A h' → ∀ t y, y ∈ A (g • h) t → y ∈ A (g • h') t := fun g h h' e t y hy => by
    have := hA g⁻¹ _ _ _ hy
    rw [inv_smul_smul, e] at this
    simpa using hA g _ _ _ this
  exact fun g h h' e => funext fun t => Set.ext fun y => ⟨key g h h' e t y, key g h' h (Eq.symm e) t y⟩

/-- A coarsest supporting record exists iff all supporting records can be merged at once. -/
theorem coarsest_iff {A : H → T → Set Y} :
    (∃ E, IsGreatest {E | Inv G E ∧ Passes G A E} E) ↔ Passes G A (sSup {E | Inv G E ∧ Passes G A E}) := by
  refine Cascade.Inquiry.Menus.SufficientPartitions.exists_isGreatest_iff_sSup_mem.trans
    ⟨And.right, fun h => ⟨fun g a b e => ?_, h⟩⟩
  have : sSup {E | Inv G E ∧ Passes G A E} ≤ Setoid.comap (g • ·) (sSup {E | Inv G E ∧ Passes G A E}) :=
    sSup_le fun E hE a b e => (le_sSup hE : E ≤ _) (hE.1 g a b e)
  exact this e

/-- The verdict record is the coarsest supporting record iff it passes and no supporting record merges two histories with different verdicts. -/
theorem verdicts_coarsest_iff {A : H → T → Set Y} (hA : MovesT G A) :
    IsGreatest {E | Inv G E ∧ Passes G A E} (verdicts A) ↔ Passes G A (verdicts A) ∧ ∀ E, Inv G E → Passes G A E → ∀ h h', E h h' → A h = A h' :=
  ⟨fun h => ⟨h.1.2, fun _ i p _ _ e => h.2 ⟨i, p⟩ e⟩, fun h => ⟨⟨verdicts_inv hA, h.1⟩, fun E hE _ _ e => h.2 E hE.1 hE.2 _ _ e⟩⟩

/-- One right deed each time: the coarsest record exists and is the verdict record, and fairness costs nothing. -/
theorem single_valued {v : H → T → Y} (hv : ∀ (g : G) h t, v (g • h) (g • t) = g • v h t) :
    IsGreatest {E | Inv G E ∧ Passes G (fun h t => {v h t}) E} (verdicts fun h t => {v h t}) := by
  have e : ∀ h h', verdicts (fun h t => ({v h t} : Set Y)) h h' ↔ v h = v h' := fun h h' => by
    change (fun t => ({v h t} : Set Y)) = (fun t => {v h' t}) ↔ _
    simp [funext_iff]
  refine (verdicts_coarsest_iff ?_).2 ⟨fun h t => ⟨v h t, fun h' k => ?_, fun g k kt => ?_⟩, fun E _ p h h' k => ?_⟩
  · rintro g h t y rfl; exact (hv g h t).symm
  · exact (congrFun ((e _ _).1 k) t).symm
  · rw [← hv, kt, (e _ _).1 k]
  · refine (e h h').2 (funext fun t => ?_)
    obtain ⟨y, hy, -⟩ := p h' t
    exact (hy h k).symm.trans (hy h' (E.refl _))

/-- Without symmetries two histories can share a record iff at each withdrawal some deed is right for both. -/
theorem merge_iff [Subsingleton G] {A : H → T → Set Y} (ne : ∀ h t, (A h t).Nonempty) (h h' : H) :
    (∃ E, Inv G E ∧ Passes G A E ∧ E h h') ↔ ∀ t, (A h t ∩ A h' t).Nonempty := by
  have one : ∀ g : G, g = 1 := fun g => Subsingleton.elim _ _
  constructor
  · rintro ⟨E, -, p, e⟩ t
    obtain ⟨y, hy, -⟩ := p h' t
    exact ⟨y, hy h e, hy h' (E.refl _)⟩
  · intro k
    let E : Setoid H := ⟨fun a b => a = b ∨ (a = h ∨ a = h') ∧ (b = h ∨ b = h'), fun _ => .inl rfl,
      fun e => e.imp Eq.symm And.symm, fun {a b c} e e' => by
        rcases e with rfl | e
        · exact e'
        rcases e' with rfl | e'
        exacts [.inr e, .inr ⟨e.1, e'.2⟩]⟩
    refine ⟨E, fun g a b e => by simpa [one g] using e, fun a t => ?_, .inr ⟨.inl rfl, .inr rfl⟩⟩
    by_cases ha : a = h ∨ a = h'
    · obtain ⟨y, h1, h2⟩ := k t
      refine ⟨y, fun b e => ?_, fun g _ _ => by simp [one g]⟩
      rcases e with rfl | e
      · rcases ha with rfl | rfl <;> assumption
      · rcases e.1 with rfl | rfl <;> assumption
    · obtain ⟨y, hy⟩ := ne a t
      refine ⟨y, fun b e => ?_, fun g _ _ => by simp [one g]⟩
      rcases e with rfl | e
      exacts [hy, absurd e.2 ha]
end Criterion

/-- Withdrawals in the order made, newest first. -/
instance listAct {G S : Type*} [Group G] [MulAction G S] : MulAction G (List S) where
  smul g l := l.map (g • ·)
  one_smul l := by change l.map _ = l; simp
  mul_smul a b l := by change l.map _ = (l.map _).map _; simp [mul_smul, Function.comp_def]

/-! ### The two-source swap, completely.  A history: who spoke first, and whether the other spoke too. -/
section Swap
abbrev Two := Equiv.Perm Bool
/-- Who spoke first, and whether the other spoke as well. -/
@[ext] structure Said where
  first : Bool
  both : Bool
deriving DecidableEq, Fintype
instance : MulAction Two Said where
  smul g h := ⟨g h.first, h.both⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- Withdrawals: `t.gone s` says that `s` is withdrawn. -/
@[ext] structure Out where
  gone : Bool → Bool
deriving Fintype
instance : DecidableEq Out := fun a b => decidable_of_iff (a.gone = b.gone) Out.ext_iff.symm
instance outAct : MulAction Two Out where
  smul g t := ⟨fun s => t.gone (g⁻¹ s)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def last (h : Said) : Bool := if h.both then !h.first else h.first
def sw : Two := Equiv.swap false true

/-- "Name a source", any will do. -/
def anyName : Said → Out → Set Bool := fun _ _ => Set.univ
theorem anyName_moves : MovesT Two anyName := fun _ _ _ _ _ => trivial

/-- A record serves iff it never confuses a history with its mirror image. -/
theorem any_supports_iff {E : Setoid Said} (hE : Inv Two E) : Supports Two anyName E ↔ ∀ h, ¬ E (sw • h) h := by
  rw [supports_iff anyName_moves hE]
  constructor
  · intro p h e
    obtain ⟨y, -, hy⟩ := p h ⟨fun _ => false⟩
    have := hy sw e rfl
    revert this; cases y <;> decide
  · intro n h t
    refine ⟨true, fun _ _ => trivial, fun g e _ => ?_⟩
    have : g = 1 ∨ g = sw := by clear * -; revert g; decide
    rcases this with rfl | rfl
    exacts [rfl, absurd e (n h)]

theorem ker_inv {Z : Type*} [MulAction Two Z] (k : Said → Z) (hk : ∀ (g : Two) h, k (g • h) = g • k h) : Inv Two (Setoid.ker k) :=
  fun g h h' e => by rw [Setoid.ker_def] at *; rw [hk, hk, e]
theorem first_inv : Inv Two (Setoid.ker Said.first) := ker_inv _ fun _ _ => rfl
theorem last_inv : Inv Two (Setoid.ker last) := ker_inv _ (by decide)

/-- The records that serve are those that keep at least the first bearer, or at least the last. -/
theorem any_supports_iff' {E : Setoid Said} (hE : Inv Two E) :
    Supports Two anyName E ↔ E ≤ Setoid.ker Said.first ∨ E ≤ Setoid.ker last := by
  rw [any_supports_iff hE]
  constructor
  · intro n
    by_contra hc
    simp only [not_or, Setoid.le_def, not_forall] at hc
    obtain ⟨⟨a, b, e, h⟩, ⟨c, d, e', h'⟩⟩ := hc
    rw [Setoid.ker_def] at h h'
    have dicho : ∀ a b : Said, a.first ≠ b.first → b = sw • a ∨ (b.first = !a.first ∧ b.both = !a.both) := by decide
    have dicho' : ∀ a b : Said, last a ≠ last b → b = sw • a ∨ (b.first = a.first ∧ b.both = !a.both) := by decide
    rcases dicho a b h with rfl | h1
    · exact n a (E.symm e)
    rcases dicho' c d h' with rfl | h2
    · exact n c (E.symm e')
    have fin : ∀ a b c d : Said, (b.first = !a.first ∧ b.both = !a.both) → (d.first = c.first ∧ d.both = !c.both) →
        (c = a ∧ d = sw • b) ∨ (c = sw • a ∧ d = b) ∨ (c = b ∧ d = sw • a) ∨ (c = sw • b ∧ d = a) := by decide
    have ss : ∀ a : Said, sw • sw • a = a := by decide
    rcases fin a b c d h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact n b (E.trans (E.symm e') e)
    · exact n a (E.trans e' (E.symm e))
    · exact n a (E.trans (E.symm e') (E.symm e))
    · exact n b (E.trans e' e)
  · have m : ∀ h : Said, (sw • h).first ≠ h.first ∧ last (sw • h) ≠ last h := by decide
    rintro (h | h) a e
    exacts [(m a).1 (h e), (m a).2 (h e)]

/-- So the first bearer serves, nothing coarser does, and yet there is no coarsest record: the last bearer serves as well. -/
theorem no_coarsest : Supports Two anyName (Setoid.ker Said.first) ∧ Supports Two anyName (Setoid.ker last) ∧
    (∀ E, Inv Two E → Supports Two anyName E → Setoid.ker Said.first ≤ E → E = Setoid.ker Said.first) ∧
    (¬ Supports Two anyName (verdicts anyName)) ∧ ¬ ∃ E, IsGreatest {E | Inv Two E ∧ Passes Two anyName E} E := by
  have s1 := (any_supports_iff' first_inv).2 (.inl le_rfl)
  have s2 := (any_supports_iff' last_inv).2 (.inr le_rfl)
  have b : ¬ Setoid.ker Said.first ≤ Setoid.ker last := fun h =>
    absurd (h (show (Setoid.ker Said.first) ⟨true, true⟩ ⟨true, false⟩ from rfl)) (by rw [Setoid.ker_def]; decide)
  have c : ¬ Setoid.ker last ≤ Setoid.ker Said.first := fun h =>
    absurd (h (show (Setoid.ker last) ⟨true, true⟩ ⟨false, false⟩ from rfl)) (by rw [Setoid.ker_def]; decide)
  refine ⟨s1, s2, fun E i s l => ?_, ?_, ?_⟩
  · rcases (any_supports_iff' i).1 s with h | h
    exacts [le_antisymm h l, absurd (l.trans h) b]
  · rw [any_supports_iff (verdicts_inv anyName_moves)]
    exact fun h => h ⟨true, true⟩ rfl
  · rintro ⟨E, ⟨i, p⟩, u⟩
    rcases (any_supports_iff' i).1 ((supports_iff anyName_moves i).2 p) with h | h
    · exact c ((u ⟨last_inv, (supports_iff anyName_moves last_inv).1 s2⟩).trans h)
    · exact b ((u ⟨first_inv, (supports_iff anyName_moves first_inv).1 s1⟩).trans h)

/-- `s` spoke. -/
def spoke (h : Said) (s : Bool) : Bool := h.both || s == h.first
/-- "Cite somebody who said it and is not withdrawn; if there is nobody, say so." -/
def citeB (h : Said) (t : Out) : Option Bool → Bool
  | some s => spoke h s && !t.gone s
  | none => !(spoke h true && !t.gone true) && !(spoke h false && !t.gone false)
def cite (h : Said) (t : Out) : Set (Option Bool) := {y | citeB h t y = true}
theorem cite_moves : MovesT Two cite := by unfold MovesT cite; simp only [Set.mem_ofPred_eq]; decide
/-- Now only the whole history serves: the support and the first bearer.  The verdict record forgets just who was first. -/
theorem cite_supports_iff {E : Setoid Said} (hE : Inv Two E) : Supports Two cite E ↔ E = ⊥ := by
  rw [supports_iff cite_moves hE]
  constructor
  · intro p
    refine le_antisymm (fun h h' e => ?_) bot_le
    by_contra hne
    have key : ∀ h h' : Said, h ≠ h' → (∃ t, ∀ y, ¬ (citeB h t y = true ∧ citeB h' t y = true)) ∨
        (h = sw • h' ∧ ∀ y, citeB h' ⟨fun _ => false⟩ y = true → sw • y ≠ y) := by decide
    rcases key h h' hne with ⟨t, k⟩ | ⟨rfl, k⟩
    · obtain ⟨y, hy, -⟩ := p h' t
      exact k y ⟨hy h e, hy h' (E.refl _)⟩
    · obtain ⟨y, hy, hf⟩ := p h' ⟨fun _ => false⟩
      exact k y (hy h' (E.refl _)) (hf sw e rfl)
  · rintro rfl
    have key : ∀ h t, ∃ y, citeB h t y = true ∧ ∀ g : Two, g • h = h → g • t = t → g • y = y := by decide
    intro h t
    obtain ⟨y, h1, h2⟩ := key h t
    exact ⟨y, fun h' e => by rw [Setoid.bot_def] at e; exact e ▸ h1, h2⟩
theorem cite_verdicts (h h' : Said) : verdicts cite h h' ↔ ∀ s, spoke h s = spoke h' s := by
  have key : ∀ h h' : Said, (∀ t y, citeB h t y = citeB h' t y) ↔ ∀ s, spoke h s = spoke h' s := by decide
  rw [← key]
  exact ⟨fun e t y => Bool.eq_iff_iff.2 (Set.ext_iff.1 (congrFun e t) y), fun e => funext fun t => Set.ext fun y => Bool.eq_iff_iff.1 (e t y)⟩
theorem cite_fails : ¬ Supports Two cite (verdicts cite) ∧ ¬ Supports Two cite (Setoid.ker Said.first) ∧ Supports Two cite ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_, (cite_supports_iff fun g h h' e => by rw [Setoid.bot_def] at *; rw [e]).2 rfl⟩
  · have := (cite_supports_iff (verdicts_inv cite_moves)).1 h
    have k : verdicts cite ⟨true, true⟩ ⟨false, true⟩ := (cite_verdicts _ _).2 (by decide)
    rw [this, Setoid.bot_def] at k; exact absurd k (by decide)
  · have := (cite_supports_iff first_inv).1 h
    have k : Setoid.ker Said.first ⟨true, true⟩ ⟨true, false⟩ := rfl
    rw [this, Setoid.bot_def] at k; exact absurd k (by decide)
end Swap

/-! ### Two ways to break the naive test -/
section Break
/-- Six histories: three, and their mirror images. Two deeds that the mirror leaves alone. -/
@[ext] structure Six where
  pos : Fin 3
  side : Bool
deriving DecidableEq, Fintype
instance : MulAction Two Six where
  smul g h := ⟨h.pos, g h.side⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
inductive Claim | p | q
deriving DecidableEq
instance : Fintype Claim := ⟨{.p, .q}, fun x => by cases x <;> decide⟩
instance : MulAction Two Claim where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- `p` is right at positions 0, 1 and `q` at positions 1, 2. -/
def six (h : Six) (_ : Unit) : Set Claim := {y | if y = .p then h.pos ≠ 2 else h.pos ≠ 0}
/-- Merges positions 0, 1 on one side and 1, 2 on the other. -/
def code (h : Six) : Fin 4 := if h.side then (if h.pos = 2 then 1 else 0) else (if h.pos = 0 then 2 else 3)
/-- The test read off a record on which the symmetries do not act passes, and yet there is no fair right policy. -/
theorem naive_test_breaks : 
    MovesT Two six ∧ Passes Two six (Setoid.ker code) ∧ ¬ Supports Two six (Setoid.ker code) := by
  refine ⟨fun g h _ y k => k, fun h t => ?_, ?_⟩
  · have key : ∀ h : Six, ∃ y : Claim, ∀ h' : Six, code h' = code h → if y = .p then h'.pos ≠ 2 else h'.pos ≠ 0 := by decide
    obtain ⟨y, hy⟩ := key h
    exact ⟨y, fun h' e => hy h' e, fun _ _ _ => rfl⟩
  · rintro ⟨f, h1, h2, h3⟩
    have m : ∀ p, f ⟨p, true⟩ () = f ⟨p, false⟩ () := fun p => (h2 sw ⟨p, false⟩ ()).symm ▸ rfl
    have a := congrFun (h1 ⟨0, true⟩ ⟨1, true⟩ rfl) ()
    have b := congrFun (h1 ⟨1, false⟩ ⟨2, false⟩ rfl) ()
    have c := h3 ⟨0, true⟩ (); have d := h3 ⟨2, false⟩ ()
    rw [← b, ← m, ← a] at d
    revert c d; cases f ⟨0, true⟩ () <;> simp [six]

/-- "When both are withdrawn, name one of them to be asked again; otherwise nobody." -/
def again (_ : Unit) (t : Out) : Set (Option Bool) := {y | y.isSome = (t.gone true && t.gone false)}
def out (l : List Bool) : Out := ⟨fun s => decide (s ∈ l)⟩
/-- One who sees which are withdrawn cannot do it fairly; one who sees in which order can. -/
theorem order_matters : ¬ Supports Two again ⊤ ∧ Supports Two (fun h l => again h (out l)) ⊤ := by
  constructor
  · rintro ⟨f, -, h2, h3⟩
    have := h2 sw () ⟨fun _ => true⟩
    have k := h3 () ⟨fun _ => true⟩
    change f () ⟨fun _ => true⟩ = sw • f () ⟨fun _ => true⟩ at this
    revert this k; generalize f () ⟨fun _ => true⟩ = y; revert y; simp only [again, Set.mem_ofPred_eq]; decide
  · refine ⟨fun _ l => if ((out l).gone true && (out l).gone false) = true then l.head? else none, fun _ _ _ => rfl, fun g _ l => ?_, fun _ l => ?_⟩
    · have e : ((out (g • l)).gone true && (out (g • l)).gone false) = ((out l).gone true && (out l).gone false) := by
        have : ∀ s, (out (g • l)).gone (g s) = (out l).gone s := fun s => by
          simp only [out]; exact decide_eq_decide.2 (List.mem_map_of_injective g.injective)
        have hg : g = 1 ∨ g = sw := by clear * -; revert g; decide
        have h1 := this true; have h2 := this false
        rcases hg with rfl | rfl
        · exact congrArg₂ _ h1 h2
        · rw [Bool.and_comm]; exact congrArg₂ _ h1 h2
      simp only [e]
      split
      · cases l <;> rfl
      · rfl
    · simp only [again, Set.mem_ofPred_eq]
      split
      · next h => rw [h]; cases l <;> simp_all [out]
      · next h => simp at h ⊢; exact h
end Break

/-! ## 2. Stages -/
section Stages
variable {G H S T Y : Type*} [Group G] [MulAction G H] [MulAction G S] [MulAction G T] [MulAction G Y]

/-- Unlinked stages: if each stage taken alone has a policy (fair to the symmetries of that stage), one policy serves all. -/
theorem unlinked {A : H → T → Set Y} (hA : MovesT G A) {E : Setoid H} (hE : Inv G E) :
    Supports G A E ↔ ∀ t, ∃ f : H → Y, (∀ h h', E h h' → f h = f h') ∧ (∀ g : G, g • t = t → ∀ h, f (g • h) = g • f h) ∧ ∀ h, f h ∈ A h t := by
  constructor
  · rintro ⟨f, h1, h2, h3⟩ t
    exact ⟨fun h => f h t, fun h h' e => congrFun (h1 h h' e) t, fun g e h => by have := h2 g h t; rwa [e] at this, fun h => h3 h t⟩
  · intro k
    refine (supports_iff hA hE).2 fun h t => ?_
    obtain ⟨f, h1, h2, h3⟩ := k t
    exact ⟨f h, fun h' e => h1 h' h e ▸ h3 h', fun g e et => by rw [← h2 g et]; exact h1 _ _ e⟩

/-- A deed done is kept while it remains right. -/
def Keeps (A : H → List S → Set Y) (f : H → List S → Y) : Prop := ∀ h l x, f h l ∈ A h (x :: l) → f h (x :: l) = f h l

theorem smul_cons' (g : G) (x : S) (l : List S) : g • (x :: l) = (g • x) :: (g • l) := rfl

/-- **One bit a stage is enough.** If the record passes at every stage there is a fair, right, keeping policy which sees the
record and, at each withdrawal, whether the deed done is still right. -/
theorem one_bit {A : H → List S → Set Y} (hA : MovesT G A) {E : Setoid H} (hE : Inv G E) (p : Passes G A E) :
    ∃ f : H → List S → Y, (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧ (∀ h l, f h l ∈ A h l) ∧ Keeps A f ∧
      ∀ h h', E h h' → ∀ l, (∀ x l', (x :: l') <:+ l → (f h l' ∈ A h (x :: l') ↔ f h' l' ∈ A h' (x :: l'))) → f h l = f h' l := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := (supports_iff hA hE).2 p
  let f : H → List S → Y := fun h l => List.rec (c h []) (fun x l y => if y ∈ A h (x :: l) then y else c h (x :: l)) l
  have f0 : ∀ h, f h [] = c h [] := fun _ => rfl
  have f1 : ∀ h x l, f h (x :: l) = if f h l ∈ A h (x :: l) then f h l else c h (x :: l) := fun _ _ _ => rfl
  have back : ∀ (g : G) h t y, g • y ∈ A (g • h) (g • t) ↔ y ∈ A h t := fun g h t y =>
    ⟨fun k => by have := hA g⁻¹ _ _ _ k; simpa using this, hA g h t y⟩
  refine ⟨f, fun g h l => ?_, fun h l => ?_, fun h l x k => by rw [f1, ite_eq_left k], fun h h' e l => ?_⟩
  · induction l with
    | nil => exact h2 g h []
    | cons x l ih =>
      rw [smul_cons', f1, f1, ih, ← smul_cons', h2]
      simp only [back]
      split <;> rfl
  · cases l with
    | nil => exact h3 h []
    | cons x l => rw [f1]; split; assumption; exact h3 h _
  · induction l with
    | nil => intro _; rw [f0, f0, h1 _ _ e]
    | cons x l ih =>
      intro k
      have i := ih fun y l' s => k y l' (s.trans (List.suffix_cons x l))
      have := k x l List.suffix_rfl
      rw [f1, f1, h1 _ _ e]
      rw [i] at this ⊢
      exact if_congr this rfl rfl

/-- So a record that passes at every stage and determines the verdicts is safe when the stages are linked. -/
theorem verdict_safe {A : H → List S → Set Y} (hA : MovesT G A) {E : Setoid H} (hE : Inv G E) (p : Passes G A E) (v : E ≤ verdicts A) :
    ∃ f : H → List S → Y, (∀ h h', E h h' → f h = f h') ∧ (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧ (∀ h l, f h l ∈ A h l) ∧ Keeps A f := by
  obtain ⟨f, h1, h2, h3, h4⟩ := one_bit hA hE p
  refine ⟨f, fun h h' e => funext fun l => ?_, h1, h2, h3⟩
  have a : A h = A h' := v e
  suffices ∀ l l', l' <:+ l → f h l' = f h' l' from this l l List.suffix_rfl
  intro l
  induction l with
  | nil => intro l' s; rw [List.suffix_nil.1 s]; exact h4 h h' e [] fun x l' s => by simp at s
  | cons x l ih =>
    intro l' s
    rcases List.suffix_cons_iff.1 s with rfl | s
    · refine h4 h h' e _ fun y l'' s' => ?_
      have : l'' <:+ l := by
        rcases List.suffix_cons_iff.1 s' with q | q
        · obtain ⟨-, rfl⟩ := List.cons.inj q; exact List.suffix_rfl
        · exact (List.suffix_cons y l'').trans q
      rw [a, ih _ this]
    · exact ih _ s

/-- Symmetries of the record and of the ordered withdrawals fix the deed. -/
def Fix (G : Type*) {H S Y : Type*} [Group G] [MulAction G H] [MulAction G S] [MulAction G Y] (E : Setoid H) (h : H) (l : List S) (y : Y) : Prop :=
  ∀ g : G, E (g • h) h → g • l = l → g • y = y
/-- `Good n l h y`: with `n` withdrawals to come, `y` is right for all behind the record, and after any next withdrawal either
it is good again, or it is right for none behind the record and some fixed deed is good. -/
def Good (G : Type*) {H S Y : Type*} [Group G] [MulAction G H] [MulAction G S] [MulAction G Y] (A : H → List S → Set Y) (E : Setoid H) :
    ℕ → List S → H → Y → Prop
  | 0, l, h, y => ∀ h', E h' h → y ∈ A h' l
  | n + 1, l, h, y => (∀ h', E h' h → y ∈ A h' l) ∧ ∀ x, Good G A E n (x :: l) h y ∨
      ((∀ h', E h' h → y ∉ A h' (x :: l)) ∧ ∃ z, Good G A E n (x :: l) h z ∧ Fix G E h (x :: l) z)
/-- One fair policy from the record, right and keeping through `n` withdrawals. -/
def Linked (G : Type*) {H S Y : Type*} [Group G] [MulAction G H] [MulAction G S] [MulAction G Y] (A : H → List S → Set Y) (E : Setoid H) (n : ℕ) : Prop :=
  ∃ f : H → List S → Y, (∀ h h', E h h' → f h = f h') ∧ (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧
    (∀ h l, l.length ≤ n → f h l ∈ A h l) ∧ ∀ h l x, l.length < n → f h l ∈ A h (x :: l) → f h (x :: l) = f h l

theorem Good.right {A : H → List S → Set Y} {E : Setoid H} {n : ℕ} {l : List S} {h : H} {y : Y} (k : Good G A E n l h y) :
    ∀ h', E h' h → y ∈ A h' l := by cases n; exacts [k, k.1]
theorem fix_move {E : Setoid H} (hE : Inv G E) (g : G) {l : List S} {h : H} {y : Y} (k : Fix G E h l y) : Fix G E (g • h) (g • l) (g • y) := by
  intro a e el
  have := k (g⁻¹ * a * g) (by have := hE g⁻¹ _ _ e; simpa [mul_smul] using this) (by simp [mul_smul, el])
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
  exact this
theorem good_move {A : H → List S → Set Y} (hA : MovesT G A) {E : Setoid H} (hE : Inv G E) (g : G) (n : ℕ) :
    ∀ {l : List S} {h : H} {y : Y}, Good G A E n l h y → Good G A E n (g • l) (g • h) (g • y) := by
  have r : ∀ (g : G) {l : List S} {h : H} {y : Y}, (∀ h', E h' h → y ∈ A h' l) → ∀ h', E h' (g • h) → g • y ∈ A h' (g • l) := by
    intro g l h y k h' e
    have := hA g _ _ _ (k (g⁻¹ • h') (by have := hE g⁻¹ _ _ e; simpa using this))
    simpa using this
  induction n with
  | zero => exact fun k => r g k
  | succ n ih =>
    intro l h y k
    refine ⟨r g k.1, fun x => ?_⟩
    have ex : x :: (g • l) = g • ((g⁻¹ • x) :: l) := by rw [smul_cons', smul_inv_smul]
    rw [ex]
    rcases k.2 (g⁻¹ • x) with a | ⟨a, z, b, c⟩
    · exact .inl (ih a)
    · refine .inr ⟨fun h' e q => a (g⁻¹ • h') (by have := hE g⁻¹ _ _ e; simpa using this) ?_, _, ih b, fix_move hE g c⟩
      have := hA g⁻¹ _ _ _ q; simpa using this
theorem good_rec {A : H → List S → Set Y} {E : Setoid H} (hE : Inv G E) {h h' : H} (e : E h h') (n : ℕ) :
    ∀ {l : List S} {y : Y}, Good G A E n l h y → Good G A E n l h' y := by
  induction n with
  | zero => exact fun k a q => k a (E.trans q (E.symm e))
  | succ n ih =>
    refine fun k => ⟨fun a q => k.1 a (E.trans q (E.symm e)), fun x => (k.2 x).imp ih ?_⟩
    rintro ⟨a, z, b, c⟩
    exact ⟨fun w q => a w (E.trans q (E.symm e)), z, ih b, fun g q => c g (E.trans (E.trans (hE g _ _ e) q) (E.symm e))⟩

/-- **The criterion for linked stages.** -/
theorem linked_iff {A : H → List S → Set Y} (hA : MovesT G A) {E : Setoid H} (hE : Inv G E) (n : ℕ) :
    Linked G A E n ↔ ∀ h, ∃ y, Good G A E n [] h y ∧ Fix G E h ([] : List S) y := by
  classical
  constructor
  · rintro ⟨f, h1, h2, h3, h4⟩ h
    have fx : ∀ l, Fix G E h l (f h l) := fun l g e el => by
      have := h2 g h l; rw [el, h1 _ _ e] at this; exact this.symm
    refine ⟨f h [], ?_, fx []⟩
    have rt : ∀ l : List S, l.length ≤ n → ∀ h', E h' h → f h l ∈ A h' l := fun l hl h' e => h1 _ _ e ▸ h3 h' l hl
    suffices ∀ m (l : List S), l.length + m ≤ n → Good G A E m l h (f h l) from this n [] (by simp)
    intro m
    induction m with
    | zero => exact fun l hl => rt l hl
    | succ m ih =>
      refine fun l hl => ⟨rt l (by omega), fun x => ?_⟩
      have i := ih (x :: l) (by simp only [List.length_cons]; omega)
      by_cases q : ∃ h', E h' h ∧ f h l ∈ A h' (x :: l)
      · obtain ⟨h', e, q⟩ := q
        rw [← h1 _ _ e] at q
        have := h4 h' l x (by omega) q
        rw [h1 _ _ e] at this
        rw [this] at i; exact .inl i
      · push Not at q
        exact .inr ⟨q, _, i, fx _⟩
  · intro k
    rcases isEmpty_or_nonempty H with hH | ⟨⟨a⟩⟩
    · exact ⟨fun h => hH.elim h, fun h => hH.elim h, fun _ h => hH.elim h, fun h => hH.elim h, fun h => hH.elim h⟩
    have : Nonempty Y := ⟨(k a).choose⟩
    obtain ⟨s, s1, s2, s3⟩ := (select (G := G) (B := fun h => {y | Good G A E n [] h y})
      (fun g h y q => good_move hA hE g n (l := []) q) hE).2 fun h => by
        obtain ⟨y, q, w⟩ := k h
        exact ⟨y, fun h' e => good_rec hE (E.symm e) n q, fun g e => w g e rfl⟩
    -- a fresh deed, where there is a good one
    let B : H → List S → Set (Option Y) := fun h l => {o | (∃ z, o = some z ∧ Good G A E (n - l.length) l h z) ∨
      (o = none ∧ ¬ ∃ z, Good G A E (n - l.length) l h z ∧ Fix G E h l z)}
    have len : ∀ (g : G) (l : List S), (g • l).length = l.length := fun g l => List.length_map ..
    have hB : MovesT G B := by
      rintro g h l o (⟨z, rfl, q⟩ | ⟨rfl, q⟩)
      · exact .inl ⟨g • z, rfl, by rw [len]; exact good_move hA hE g _ q⟩
      · refine .inr ⟨rfl, ?_⟩
        rintro ⟨z, a, b⟩
        rw [len] at a
        have a' := good_move hA hE g⁻¹ _ a; have b' := fix_move hE g⁻¹ b
        rw [inv_smul_smul, inv_smul_smul] at a' b'
        exact q ⟨_, a', b'⟩
    obtain ⟨c, c1, c2, c3⟩ := (supports_iff hB hE).2 fun h l => by
      by_cases q : ∃ z, Good G A E (n - l.length) l h z ∧ Fix G E h l z
      · obtain ⟨z, a, b⟩ := q
        exact ⟨some z, fun h' e => .inl ⟨z, rfl, good_rec hE (E.symm e) _ a⟩, fun g e el => congrArg some (b g e el)⟩
      · refine ⟨none, fun h' e => .inr ⟨rfl, ?_⟩, fun _ _ _ => rfl⟩
        rintro ⟨z, a, b⟩
        exact q ⟨z, good_rec hE e _ a, fun g w => b g (E.trans (E.trans (hE g _ _ e) w) (E.symm e))⟩
    let f : H → List S → Y := fun h l => List.rec (s h)
      (fun x l y => if Good G A E (n - (x :: l).length) (x :: l) h y then y else (c h (x :: l)).getD y) l
    have f1 : ∀ h x l, f h (x :: l) = if Good G A E (n - (x :: l).length) (x :: l) h (f h l) then f h l
      else (c h (x :: l)).getD (f h l) := fun _ _ _ => rfl
    have inv : ∀ h l, l.length ≤ n → Good G A E (n - l.length) l h (f h l) := by
      intro h l
      induction l with
      | nil => exact fun _ => s3 h
      | cons x l ih =>
        intro hl
        rw [f1]
        split
        · assumption
        next no =>
          rw [List.length_cons] at hl
          have i := ih (by omega)
          have e : n - l.length = (n - (x :: l).length) + 1 := by rw [List.length_cons]; omega
          rw [e] at i
          rcases i.2 x with q | ⟨-, q⟩
          · exact absurd q no
          · rcases c3 h (x :: l) with ⟨z, a, b⟩ | ⟨-, b⟩
            · rw [a]; exact b
            · exact absurd q b
    refine ⟨f, fun h h' e => funext fun l => ?_, fun g h l => ?_, fun h l hl => (inv h l hl).right h (E.refl _), fun h l x hl q => ?_⟩
    · induction l with
      | nil => exact s1 _ _ e
      | cons x l ih =>
        rw [f1, f1, ih, c1 _ _ e]
        exact if_congr ⟨good_rec hE e _, good_rec hE (E.symm e) _⟩ rfl rfl
    · induction l with
      | nil => exact s2 g h
      | cons x l ih =>
        rw [smul_cons', f1, f1, ih, ← smul_cons', c2, len]
        have : Good G A E (n - (x :: l).length) (g • (x :: l)) (g • h) (g • f h l) ↔ Good G A E (n - (x :: l).length) (x :: l) h (f h l) :=
          ⟨fun q => by have := good_move hA hE g⁻¹ _ q; simpa only [inv_smul_smul] using this, good_move hA hE g _⟩
        simp only [this]
        split
        · rfl
        · cases c h (x :: l) <;> rfl
    · have i := inv h l hl.le
      have e : n - l.length = (n - (x :: l).length) + 1 := by rw [List.length_cons]; omega
      rw [e] at i
      rcases i.2 x with w | ⟨w, -⟩
      · rw [f1, ite_eq_left w]
      · exact absurd q (w h (E.refl _))
end Stages

/-! ### Two sources and two claims: every stage passes, and the stages cannot be joined -/
section Joined
/-- Two sources spoke, `first` before the other. Either both made both claims, or `first` made `p` and the other `q`. -/
@[ext] structure Case where
  first : Bool
  same : Bool
deriving DecidableEq, Fintype
instance : MulAction Two Case where
  smul g h := ⟨g h.first, h.same⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def made (h : Case) (s : Bool) (c : Claim) : Bool := h.same || ((s == h.first) == decide (c = .p))
/-- "Assert a claim that somebody not withdrawn made; if there is none, say so." -/
def standB (h : Case) (t : Out) : Option Claim → Bool
  | some c => (made h true c && !t.gone true) || (made h false c && !t.gone false)
  | none => t.gone true && t.gone false
def stand (h : Case) (l : List Bool) : Set (Option Claim) := {y | standB h (out l) y = true}
theorem out_smul (g : Two) (l : List Bool) : out (g • l) = g • out l := by
  ext s
  change decide (s ∈ l.map g) = decide (g⁻¹ s ∈ l)
  refine decide_eq_decide.2 ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, by simp⟩⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; simpa using ha
theorem stand_moves : MovesT Two stand := fun g h l y k => by
  have key : ∀ (g : Two) h t y, standB h t y = true → standB (g • h) (g • t) (g • y) = true := by decide
  change standB _ (out (g • l)) _ = true
  rw [out_smul]; exact key g h _ y k
/-- The record keeps who spoke first.  It passes at every stage, for every sequence of withdrawals; yet no policy that sees only this
record, fair or not, is right and keeps its deed through a single withdrawal.  Who is told whether the deed done is still right can do it. -/
theorem linked_fails : Inv Two (Setoid.ker Case.first) ∧ Passes Two stand (Setoid.ker Case.first) ∧ Supports Two stand (Setoid.ker Case.first) ∧
    (¬ ∃ f : Case → List Bool → Option Claim, (∀ h h', h.first = h'.first → f h = f h') ∧ (∀ h l, l.length ≤ 1 → f h l ∈ stand h l) ∧
      ∀ h x, f h [] ∈ stand h [x] → f h [x] = f h []) ∧ ¬ Linked Two stand (Setoid.ker Case.first) 1 := by
  have i : Inv Two (Setoid.ker Case.first) := fun g h h' e => congrArg g e
  have p : Passes Two stand (Setoid.ker Case.first) := fun h l => by
    have key : ∀ (h : Case) t, ∃ y, ∀ h' : Case, h'.first = h.first → standB h' t y = true := by decide
    obtain ⟨y, hy⟩ := key h (out l)
    exact ⟨y, hy, fun g _ _ => by cases y <;> rfl⟩
  have no : ¬ ∃ f : Case → List Bool → Option Claim, (∀ h h', h.first = h'.first → f h = f h') ∧ (∀ h l, l.length ≤ 1 → f h l ∈ stand h l) ∧
      ∀ h x, f h [] ∈ stand h [x] → f h [x] = f h [] := by
    rintro ⟨f, h1, h2, h3⟩
    have e := h1 ⟨true, true⟩ ⟨true, false⟩ rfl
    have a := h2 ⟨true, true⟩ [] (by simp)
    have k : ∀ x, f ⟨true, true⟩ [] ∈ stand ⟨true, true⟩ [x] → f ⟨true, true⟩ [] ∈ stand ⟨true, false⟩ [x] := fun x q => by
      have r := h2 ⟨true, false⟩ [x] (by simp)
      rwa [← e, h3 _ x q] at r
    have k1 := k true; have k2 := k false
    revert a k1 k2
    generalize f ⟨true, true⟩ [] = y
    have key : ∀ y, standB ⟨true, true⟩ (out []) y = true → (standB ⟨true, true⟩ (out [true]) y = true → standB ⟨true, false⟩ (out [true]) y = true) →
      (standB ⟨true, true⟩ (out [false]) y = true → standB ⟨true, false⟩ (out [false]) y = true) → False := by decide
    exact key y
  exact ⟨i, p, (supports_iff stand_moves i).2 p, no, fun ⟨f, h1, _, h3, h4⟩ => no ⟨f, h1, h3, fun h x => h4 h [] x (by simp)⟩⟩
/-- Two histories that the exchange of sources leaves alone. -/
inductive Pair | strict | loose
deriving DecidableEq
instance : MulAction Two Pair where
  smul _ h := h
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- At first anything is right. When `x` was withdrawn last, naming `x` is right; naming nobody is right too in the loose history. -/
def nameLast (h : Pair) : List Bool → Set (Option Bool)
  | [] => Set.univ
  | x :: _ => {y | y = some x ∨ (h = .loose ∧ y = none)}
/-- Fairness and linking can fail only together: a fair policy at every stage, an unfair policy that keeps its deeds throughout, and no
fair policy that keeps its deed through one withdrawal. -/
theorem fair_and_linked : MovesT Two nameLast ∧ Supports Two nameLast ⊤ ∧
    (∃ f : Pair → List Bool → Option Bool, (∀ h h', f h = f h') ∧ (∀ h l, f h l ∈ nameLast h l) ∧ Keeps nameLast f) ∧
    ¬ Linked Two nameLast ⊤ 1 := by
  refine ⟨?_, ⟨fun _ l => l.head?, fun _ _ _ => rfl, fun g _ l => ?_, fun h l => ?_⟩,
    ⟨fun _ l => some (l.headD true), fun _ _ => rfl, fun h l => ?_, fun h l x k => ?_⟩, ?_⟩
  · rintro g h (_ | ⟨x, l⟩) y k
    · trivial
    · rcases k with rfl | ⟨a, rfl⟩
      exacts [.inl rfl, .inr ⟨a, rfl⟩]
  · cases l <;> rfl
  · cases l; exacts [trivial, .inl rfl]
  · cases l; exacts [trivial, .inl rfl]
  · rcases k with k | ⟨-, k⟩
    exacts [k.symm, absurd k (by simp)]
  · rintro ⟨f, h1, h2, h3, h4⟩
    have a : f .loose [] = none := by
      have := h2 sw .loose []
      change f .loose [] = sw • f .loose [] at this
      revert this; generalize f .loose [] = y; revert y; decide
    have b := h4 .loose [] true (by simp) (by rw [a]; exact .inr ⟨rfl, rfl⟩)
    have c := h3 .strict [true] (by simp)
    rw [h1 .strict .loose trivial, b, a] at c
    rcases c with c | ⟨c, -⟩ <;> cases c
end Joined

/-! ## 3. Who erred, when parties rely on each other -/
section Reliance
open Z1 Relation
variable {N W : Type}
/-- Whom `i` stands on, itself included. -/
def reach (U : N → N → Prop) (i : N) : Set N := {j | ReflTransGen U i j}
/-- The sayings of `t` are withdrawn: they then say nothing. -/
def after (r : N → Set W) (t : Set N) : N → Set W := fun j => {w | j ∈ t ∨ w ∈ r j}
/-- The parties in error: what they hold, themselves and through those they stand on, is so in no situation. -/
def erring (U : N → N → Prop) (r : N → Set W) : Set N := {i | hold U r i = ∅}
/-- The sayings of `J` cannot all be so. -/
def Quarrel (r : N → Set W) (J : Set N) : Prop := ∀ w, ∃ j ∈ J, w ∉ r j

theorem erring_after (U : N → N → Prop) (r : N → Set W) (t : Set N) (i : N) : i ∈ erring U (after r t) ↔ Quarrel r (reach U i \ t) := by
  change hold U (after r t) i = ∅ ↔ _
  rw [Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun w => ?_
  simp only [hold, after, Set.mem_ofPred_eq, not_forall, not_or, reach, Set.mem_sdiff]
  exact ⟨fun ⟨j, a, b, c⟩ => ⟨j, ⟨a, b⟩, c⟩, fun ⟨j, ⟨a, b⟩, c⟩ => ⟨j, a, b, c⟩⟩

/-- **Sayings known, sayings withdrawn.** Two reliances give the same answers after every withdrawal of sayings iff each party
stands on all of the same least quarrels. -/
theorem quarrels_iff [Finite N] (U U' : N → N → Prop) (r : N → Set W) :
    (∀ t, erring U (after r t) = erring U' (after r t)) ↔ ∀ i J, Minimal (Quarrel r) J → (J ⊆ reach U i ↔ J ⊆ reach U' i) := by
  have up : ∀ {J K : Set N}, J ⊆ K → Quarrel r J → Quarrel r K := fun h q w => let ⟨j, a, b⟩ := q w; ⟨j, h a, b⟩
  simp only [Set.ext_iff, erring_after]
  constructor
  · have one : ∀ U U' : N → N → Prop, (∀ t i, Quarrel r (reach U i \ t) ↔ Quarrel r (reach U' i \ t)) →
        ∀ i J, Minimal (Quarrel r) J → J ⊆ reach U i → J ⊆ reach U' i := fun U U' h i J m s => by
      have := (h Jᶜ i).1 (up (fun j hj => ⟨s hj, fun k => k hj⟩) m.1)
      exact fun j hj => (m.2 this (fun j hj => not_not.1 hj.2) hj).1
    exact fun h i J m => ⟨one U U' h i J m, one U' U (fun t i => (h t i).symm) i J m⟩
  · have one : ∀ U U' : N → N → Prop, (∀ i J, Minimal (Quarrel r) J → (J ⊆ reach U i ↔ J ⊆ reach U' i)) →
        ∀ t i, Quarrel r (reach U i \ t) → Quarrel r (reach U' i \ t) := fun U U' h t i q => by
      obtain ⟨J, hJ, m⟩ := exists_minimal_le_of_wellFoundedLT (Quarrel r) _ q
      exact up (fun j hj => ⟨(h i J m).1 (fun k hk => (hJ hk).1) hj, (hJ hj).2⟩) m.1
    exact fun h t i => ⟨one U U' h t i, one U' U (fun i J m => (h i J m).symm) t i⟩

/-- **Any coherent sayings.** The record must keep exactly who stands on whom, through others included. -/
theorem reach_iff [Nontrivial W] (U U' : N → N → Prop) :
    (∀ r : N → Set W, (∀ j, (r j).Nonempty) → erring U r = erring U' r) ↔ ∀ i, reach U i = reach U' i := by
  classical
  constructor
  · obtain ⟨a, b, ab⟩ := exists_pair_ne W
    have one : ∀ U U' : N → N → Prop, (∀ r : N → Set W, (∀ j, (r j).Nonempty) → erring U r = erring U' r) → ∀ i, reach U i ⊆ reach U' i := by
      intro U U' h i j hj
      by_cases ij : i = j
      · subst ij; exact ReflTransGen.refl
      by_contra n
      let r : N → Set W := fun k => if k = j then {a} else if k = i then {b} else Set.univ
      have e : i ∈ erring U r := Set.eq_empty_iff_forall_notMem.2 fun w hw => by
        have x := hw i .refl; have y := hw j hj
        simp only [r, ij, ite_true, ite_false] at x y
        exact ab ((Set.mem_singleton_iff.1 y).symm.trans (Set.mem_singleton_iff.1 x))
      rw [h r fun k => by simp only [r]; split_ifs <;> simp] at e
      refine Set.eq_empty_iff_forall_notMem.1 e b fun k hk => ?_
      have : k ≠ j := by rintro rfl; exact n hk
      simp only [r, this, ite_false]; split_ifs <;> simp
    exact fun h i => (one U U' h i).antisymm (one U' U (fun r k => (h r k).symm) i)
  · intro h r _
    ext i
    have e : ∀ V : N → N → Prop, i ∈ erring V r ↔ Quarrel r (reach V i) := fun V => by
      have := erring_after V r ∅ i
      rwa [Set.sdiff_empty, show after r ∅ = r from funext fun j => by simp [after]] at this
    rw [e, e, h]

/-- **Reliance can be withdrawn too.** Then the record must keep every single link between different parties. -/
theorem links_iff [Nontrivial W] (U U' : N → N → Prop) :
    (∀ D : N → N → Prop, ∀ r : N → Set W, (∀ j, (r j).Nonempty) → erring (fun i j => U i j ∧ ¬ D i j) r = erring (fun i j => U' i j ∧ ¬ D i j) r) ↔
      ∀ i j, i ≠ j → (U i j ↔ U' i j) := by
  constructor
  · have one : ∀ U U' : N → N → Prop, (∀ D : N → N → Prop, ∀ i, reach (fun i j => U i j ∧ ¬ D i j) i = reach (fun i j => U' i j ∧ ¬ D i j) i) →
        ∀ i j, i ≠ j → U i j → U' i j := by
      intro U U' h i j ij u
      have : j ∈ reach (fun a b => U' a b ∧ ¬ ¬ (a = i ∧ b = j)) i := by
        rw [← h]; exact ReflTransGen.single ⟨u, not_not.2 ⟨rfl, rfl⟩⟩
      rcases ReflTransGen.cases_head this with e | ⟨c, ⟨k, q⟩, -⟩
      · exact absurd e ij
      · obtain ⟨-, rfl⟩ := not_not.1 q; exact k
    intro h i j ij
    have h' := fun D => (reach_iff (W := W) _ _).1 (h D)
    exact ⟨one U U' h' i j ij, one U' U (fun D i => (h' D i).symm) i j ij⟩
  · intro h D
    refine (reach_iff (W := W) _ _).2 fun i => ?_
    have one : ∀ U U' : N → N → Prop, (∀ i j, i ≠ j → (U i j ↔ U' i j)) → reach (fun i j => U i j ∧ ¬ D i j) i ⊆ reach (fun i j => U' i j ∧ ¬ D i j) i := by
      intro U U' h j hj
      induction hj with
      | refl => exact ReflTransGen.refl
      | @tail b c _ k ih =>
        by_cases e : b = c
        · exact e ▸ ih
        · exact ReflTransGen.tail ih ⟨(h b c e).1 k.1, k.2⟩
    exact (one U U' h).antisymm (one U' U fun i j e => (h i j e).symm)

/-! It is an instance.  Histories: who relies on whom and who says what; the symmetries rename parties and situations. -/
@[ext] structure Quar (N W : Type) where
  rel : N → N → Prop
  say : N → Set W
@[ext] structure Names (N : Type) where
  set : Set N
abbrev Ren (N W : Type) := Equiv.Perm N × Equiv.Perm W
instance : MulAction (Ren N W) (Quar N W) where
  smul g h := ⟨fun i j => h.rel (g.1⁻¹ i) (g.1⁻¹ j), fun i => {w | g.2⁻¹ w ∈ h.say (g.1⁻¹ i)}⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
instance : MulAction (Ren N W) (Names N) where
  smul g t := ⟨{i | g.1⁻¹ i ∈ t.set}⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def Names.act {N W : Type} (g : Ren N W) (o : Option N) : Option N := o.map g.1
instance : MulAction (Ren N W) (Option N) where
  smul := Names.act
  one_smul o := by cases o <;> rfl
  mul_smul _ _ o := by cases o <;> rfl
/-- All the parties in error, after the sayings `t` are withdrawn. -/
def blame (h : Quar N W) (t : Names N) : Names N := ⟨erring h.rel (after h.say t.set)⟩
theorem blame_moves (g : Ren N W) (h : Quar N W) (t : Names N) : blame (g • h) (g • t) = g • blame h t := by
  ext i
  change i ∈ erring _ _ ↔ g.1⁻¹ i ∈ erring _ _
  have a := hold_blind (g.2⁻¹ : Equiv.Perm W) (fun a b => h.rel (g.1⁻¹ a) (g.1⁻¹ b)) (fun j => after h.say t.set (g.1⁻¹ j)) i
  have b := hold_fair h.rel (after h.say t.set) g.1⁻¹ i
  change hold (fun a b => h.rel (g.1⁻¹ a) (g.1⁻¹ b)) (fun j => (g.2⁻¹ : Equiv.Perm W) ⁻¹' after h.say t.set (g.1⁻¹ j)) i = ∅ ↔ hold _ _ _ = ∅
  rw [a, show (fun j => after h.say t.set (g.1⁻¹ j)) = after h.say t.set ∘ (g.1⁻¹ : Equiv.Perm N) from rfl, b]
  exact Set.preimage_eq_empty_iff.trans ⟨fun k => by simpa [Set.disjoint_univ] using k, fun k => by rw [k]; exact Set.empty_disjoint _⟩
/-- Finding all who erred: fairness never stands in the way, and the coarsest record is that of the verdicts. -/
theorem blame_instance : IsGreatest {E | Inv (Ren N W) E ∧ Passes (Ren N W) (fun h t => {blame h t}) E} (verdicts fun (h : Quar N W) t => {blame h t}) :=
  single_valued blame_moves
/-- Naming one who erred. -/
def oneOf (h : Quar N W) (t : Names N) : Set (Option N) := {y | match y with | some i => i ∈ (blame h t).set | none => (blame h t).set = ∅}
/-- Two who contradict each other and rely on each other are both in error, and not even the whole history lets one be named fairly. -/
theorem mutual_fails (E : Setoid (Quar Bool Bool)) : (∀ i, i ∈ (blame (⟨fun _ _ => True, fun i => {i}⟩ : Quar Bool Bool) ⟨∅⟩).set) ∧
    ¬ Supports (Ren Bool Bool) (oneOf (N := Bool) (W := Bool)) E := by
  have all : ∀ i, i ∈ (blame (⟨fun _ _ => True, fun i => {i}⟩ : Quar Bool Bool) ⟨∅⟩).set := fun i =>
    (erring_after _ _ _ _).2 fun w => ⟨!w, ⟨.single trivial, id⟩, by simp⟩
  refine ⟨all, ?_⟩
  rintro ⟨f, -, h2, h3⟩
  have a := h2 (sw, sw) ⟨fun _ _ => True, fun i => {i}⟩ ⟨∅⟩
  have b := h3 ⟨fun _ _ => True, fun i => {i}⟩ ⟨∅⟩
  have e : ((sw, sw) : Ren Bool Bool) • (⟨fun _ _ => True, fun i => {i}⟩ : Quar Bool Bool) = ⟨fun _ _ => True, fun i => {i}⟩ := by
    refine Quar.ext rfl (funext fun i => Set.ext fun w => ?_)
    change sw⁻¹ w = sw⁻¹ i ↔ w = i
    exact sw⁻¹.injective.eq_iff
  have e' : ((sw, sw) : Ren Bool Bool) • (⟨∅⟩ : Names Bool) = ⟨∅⟩ := rfl
  rw [e, e'] at a
  revert a b
  generalize f _ _ = y
  rcases y with _ | y
  · intro _ b; exact (Set.eq_empty_iff_forall_notMem.1 b true (all true)).elim
  · intro a _
    have : y = sw y := Option.some.inj a
    revert this; cases y <;> decide
end Reliance

end G1
#print axioms G1.select
#print axioms G1.nonempty_of_test
#print axioms G1.supports_iff
#print axioms G1.close_inv
#print axioms G1.le_close
#print axioms G1.any_record_iff
#print axioms G1.passes_mono
#print axioms G1.passes_pull
#print axioms G1.verdicts_inv
#print axioms G1.coarsest_iff
#print axioms G1.verdicts_coarsest_iff
#print axioms G1.single_valued
#print axioms G1.merge_iff
#print axioms G1.anyName_moves
#print axioms G1.any_supports_iff
#print axioms G1.ker_inv
#print axioms G1.first_inv
#print axioms G1.last_inv
#print axioms G1.any_supports_iff'
#print axioms G1.no_coarsest
#print axioms G1.cite_moves
#print axioms G1.cite_supports_iff
#print axioms G1.cite_verdicts
#print axioms G1.cite_fails
#print axioms G1.naive_test_breaks
#print axioms G1.order_matters
#print axioms G1.unlinked
#print axioms G1.smul_cons'
#print axioms G1.one_bit
#print axioms G1.verdict_safe
#print axioms G1.Good.right
#print axioms G1.fix_move
#print axioms G1.good_move
#print axioms G1.good_rec
#print axioms G1.linked_iff
#print axioms G1.out_smul
#print axioms G1.stand_moves
#print axioms G1.linked_fails
#print axioms G1.fair_and_linked
#print axioms G1.erring_after
#print axioms G1.quarrels_iff
#print axioms G1.reach_iff
#print axioms G1.links_iff
#print axioms G1.blame_moves
#print axioms G1.blame_instance
#print axioms G1.mutual_fails
