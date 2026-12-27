import Compare1

/-!
# The sample, part 2: plans, allowances, and acts that alter the situation
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B1
open Acts
open Inquiry.Resolution (Issue mentionSome partIssue)
open Cascade.Settling (Settleable settles)
open Cascade.Settling.Remedies (SettleableFrom SettleableOn)
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Model preset lasting)
open Cascade.Withdrawal.Ledgers.EntryLedger (Fut)
open Cascade.Choice.Describability.Examples

variable {X Y ι O Q E A : Type}

/-! ## Adapters: an allowance of tests that change nothing -/

theorem cell_eq (t : ι → X → O) (Γ : Set X) (i : ι) (o : O) : Cascade.Settling.cell t Γ i o = post (look t) i o Γ :=
  (post_look t i o Γ).symm

theorem settleable_iff {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} :
    ∀ {n : ℕ} {Γ : Set X}, Settleable R t A n Γ ↔ WinIn (look t) A (answers (reply R)) n Γ
  | 0, Γ => by
    refine Iff.trans ?_ (mem_answers_reply (R := R) (Γ := Γ)).symm
    constructor
    · rintro ⟨_ | _, hw, h⟩; exacts [⟨_, h⟩, hw.elim]
    · rintro ⟨y, h⟩; exact ⟨.done y, trivial, h⟩
  | n + 1, Γ => by
    rw [winIn_succ, mem_answers_reply]
    simp only [exact_open, true_and, ← settleable_iff, ← cell_eq]
    constructor
    · rintro ⟨_ | ⟨i, k⟩, hw, h⟩
      exacts [.inl ⟨_, h⟩, .inr ⟨i, hw.1, fun o => ⟨k o, hw.2 o, h o⟩⟩]
    · rintro (⟨y, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨.done y, trivial, h⟩
      · choose k hw hk using h; exact ⟨.ask i k, ⟨hi, hw⟩, hk⟩

/-- Access that readings change is a public position. -/
theorem settleableFrom_iff {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {nxt : Q → ι → O → Q} :
    ∀ {n : ℕ} {q : Q} {Γ : Set X}, SettleableFrom R t acc nxt q n Γ ↔
      CovIn (course (look t) acc nxt) {p | p.2 ∈ answers (reply R)} n (q, Γ)
  | 0, q, Γ => by
    refine Iff.trans ?_ (mem_answers_reply (R := R) (Γ := Γ)).symm
    constructor
    · rintro ⟨_ | _, hw, h⟩; exacts [⟨_, h⟩, hw.elim]
    · rintro ⟨y, h⟩; exact ⟨.done y, trivial, h⟩
  | n + 1, q, Γ => by
    constructor
    · rintro ⟨_ | ⟨i, k⟩, hw, h⟩
      · exact .inl (mem_answers_reply.2 ⟨_, h⟩)
      · refine .inr ⟨_, ⟨i, hw.1, exact_open _ _ _ _, rfl⟩, ?_⟩
        rintro _ ⟨o, rfl⟩
        exact settleableFrom_iff.1 ⟨k o, hw.2 o, cell_eq t Γ i o ▸ h o⟩
    · rintro (h | ⟨_, ⟨i, hi, -, rfl⟩, h⟩)
      · obtain ⟨y, h⟩ := mem_answers_reply.1 h; exact ⟨.done y, trivial, h⟩
      · choose k hw hk using fun o => settleableFrom_iff.2 (h _ ⟨o, rfl⟩)
        exact ⟨.ask i k, ⟨hi, hw⟩, fun o => (cell_eq t Γ i o).symm ▸ hk o⟩

/-! ## Allowances -/

theorem settleable_iff_no_obstruction : type_of% @Cascade.Settling.settleable_iff_no_obstruction := by
  intro X Y ι O _ R t A Γ
  simp only [settleable_iff]
  rw [exists_winIn_look_iff (answers_down _) (empty_mem_answers _), mention_eq]
  rfl

theorem residue_le_iff : type_of% @Cascade.Settling.residue_le_iff := by
  intro X Y ι O R t A n Γ k
  have mono {a b : ℕ∞} (h : a ≤ b) (hs : Settleable (Cascade.Settling.orAmong R a) t A n Γ) :
      Settleable (Cascade.Settling.orAmong R b) t A n Γ := by
    rw [settleable_iff] at hs ⊢
    refine hs.mono_right fun Δ hΔ => ?_
    obtain ⟨y, hy⟩ := mem_answers_reply.1 hΔ
    refine mem_answers_reply.2 ⟨y, fun x hx => ?_⟩
    cases y with
    | inl y => exact hy x hx
    | inr C => exact ⟨(hy x hx).1, (hy x hx).2.trans h⟩
  refine ⟨fun h => ?_, fun h => sInf_le h⟩
  have hne : {k | Settleable (Cascade.Settling.orAmong R k) t A n Γ}.Nonempty :=
    ⟨⊤, settleable_iff.2 (CovIn.now (mem_answers_reply.2 ⟨.inr Set.univ, fun x _ => ⟨trivial, le_top⟩⟩) n)⟩
  exact mono h (csInf_mem hne)

theorem residue_eq_zero_iff : type_of% @Cascade.Settling.residue_eq_zero_iff := by
  intro X Y ι O R t A n Γ _
  rw [← nonpos_iff_eq_zero, residue_le_iff, settleable_iff, settleable_iff]
  constructor <;> refine CovIn.mono_right fun Δ hΔ => ?_ <;> obtain ⟨y, hy⟩ := mem_answers_reply.1 hΔ
  · cases y with
    | inl y => exact mem_answers_reply.2 ⟨y, hy⟩
    | inr C =>
      refine mem_answers_reply.2 ⟨Classical.arbitrary Y, fun x hx => ?_⟩
      have h := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 (hy x hx).2)
      exact absurd (hy x hx).1 (h ▸ Set.notMem_empty x)
  · exact mem_answers_reply.2 ⟨.inl y, hy⟩

theorem exists_report_zero_iff_cover : type_of% @Cascade.Choice.Transversal.exists_report_zero_iff_cover := by
  classical
  intro X Y ι O _ R t A Γ k
  have zero (Δ : Set X) : Settleable R t A 0 Δ ↔ ∃ y, ∀ x ∈ Δ, R x y := settleable_iff.trans mem_answers_reply
  constructor
  · rintro ⟨β, f, hf, hk⟩
    choose y hy using fun b => (zero _).1 (hf b)
    exact ⟨y '' (f '' Γ), (Set.encard_image_le _ _).trans hk,
      fun x hx => ⟨y (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, hy (f x) x ⟨hx, rfl⟩⟩⟩
  · rintro ⟨S, hk, hS⟩
    choose! y hyS hy using hS
    exact ⟨Y, y, fun b => (zero _).2 ⟨b, by rintro x ⟨hx, rfl⟩; exact hy x hx⟩,
      (Set.encard_le_encard (by rintro _ ⟨x, hx, rfl⟩; exact hyS x hx)).trans hk⟩

theorem not_settleable_indicators : type_of% @Cascade.Choice.Describability.not_settleable_indicators := by
  classical
  intro X n S h hs
  rw [settleable_iff] at hs
  have := card_le_of_indicators (by rintro _ ⟨a, rfl⟩; exact ⟨a, by funext x; congr⟩) n S hs
  omega

instance (x y : Fin 4) : Decidable (Cascade.Choice.Describability.Examples.DuplicatedCase.R x y) :=
  inferInstanceAs (Decidable (Cascade.Choice.Describability.Examples.DuplicatedCase.c x = y))

theorem settleable_one_iff : type_of% @Cascade.Choice.Describability.Examples.DuplicatedCase.settleable_one_iff := by
  intro J
  rw [settleable_iff, winIn_succ]
  simp only [exact_open, true_and, post_look, WinIn, CovIn, mem_answers_reply, Set.mem_univ, true_implies,
    Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨e, he, h⟩)
    · exact absurd h (by decide)
    · have two : ∀ e : Fin 3, (∀ o : Fin 4, ∃ y : Fin 4, ∀ x : Fin 4, DuplicatedCase.t e x = o → DuplicatedCase.R x y) →
          e = 2 := by decide
      exact two e h ▸ he
  · exact fun h => .inr ⟨2, h, by decide⟩

theorem shared_polarity : type_of% @Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests.shared_polarity := by
  intro H t Q
  have key : ∀ c, c ∈ H ↔ xor c.1 c.2.1 = xor (Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests.inst2 () c).1
      (Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests.inst2 () c).2 := by
    rintro ⟨a, b, c, d⟩
    change c = d ↔ xor a b = xor (xor a c) (xor b d)
    revert a b c d; decide
  refine ⟨⟨.ask false fun o => .done (xor o.1 o.2), ⟨rfl, fun _ => trivial⟩, ?_⟩, ?_, fun n hn => ?_,
    ⟨.ask false fun o => .ask true fun p => .done (p.1 = xor o.1 o.2),
      ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩, key⟩
  · rintro o c ⟨hc, rfl⟩; exact ((key c).1 hc).symm
  · exact Set.eq_univ_of_forall fun o => ⟨(o.1, o.2, false, false), rfl, by
      simp [Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests.inst2]⟩
  · refine not_cov_of_common (look_still t) (answers_down (reply Q)) (Set.subset_univ
      {(false, false, false, false), (false, true, false, true)}) ?_ ?_ (settleable_iff.1 hn).cov
    · intro h
      obtain ⟨p, hp⟩ := mem_answers_reply.1 h
      have h1 : p := (hp (false, false, false, false) (by simp)).2 rfl
      exact absurd ((hp (false, true, false, true) (by simp)).1 h1) (by simp [H])
    · rintro _ rfl _
      refine ⟨(false, false), ?_⟩
      rintro x (rfl | rfl) <;> exact reads_look.2 rfl
  · rintro o p c ⟨⟨-, rfl⟩, rfl⟩; exact (key c).symm

/-- A plan without replies is a tree whose replies are trivial. -/
def toPlan : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree E O Unit → Plan E O
  | .done _ => .stop
  | .ask e k => .ask e fun o => toPlan (k o)
def ofPlan : Plan E O → Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree E O Unit
  | .stop => .done ()
  | .ask e k => .ask e fun o => ofPlan (k o)

theorem within_ofPlan {A : Set E} : ∀ (p : Plan E O) (n : ℕ), (ofPlan p).Within A n ↔ p.Within A n
  | .stop, n => by cases n <;> exact Iff.rfl
  | .ask _ _, 0 => Iff.rfl
  | .ask _ k, n + 1 => and_congr_right fun _ => forall_congr' fun o => within_ofPlan (k o) n
theorem within_toPlan {A : Set E} : ∀ (p : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree E O Unit) (n : ℕ),
    p.Within A n ↔ (toPlan p).Within A n
  | .done _, n => by cases n <;> exact Iff.rfl
  | .ask _ _, 0 => Iff.rfl
  | .ask _ k, n + 1 => and_congr_right fun _ => forall_congr' fun o => within_toPlan (k o) n
theorem splits_ofPlan (t : ι → X → O) (S : Set X) :
    ∀ p : Plan ι O, Cascade.Choice.Transversal.Allowance.splitOnRoute t (ofPlan p) S ↔ p.Splits t S
  | .stop => Iff.rfl
  | .ask _ k => or_congr_right (forall_congr' fun o => imp_congr_right fun _ => splits_ofPlan t S (k o))
theorem splits_toPlan (t : ι → X → O) (S : Set X) : ∀ p : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree ι O Unit,
    Cascade.Choice.Transversal.Allowance.splitOnRoute t p S ↔ (toPlan p).Splits t S
  | .done _ => Iff.rfl
  | .ask _ k => or_congr_right (forall_congr' fun o => imp_congr_right fun _ => splits_toPlan t S (k o))

theorem settleable_iff_exists_splitOnRoute :
    type_of% @Cascade.Choice.Transversal.Allowance.settleable_iff_exists_splitOnRoute := by
  intro X Y ι O _ R t A n Γ
  rw [settleable_iff, Plan.winIn_iff, mention_eq]
  simp only [Plan.leads_look_iff (answers_down _) (empty_mem_answers _)]
  constructor
  · rintro ⟨p, hw, h⟩
    exact ⟨ofPlan p, (within_ofPlan p n).2 hw, fun S a b c => (splits_ofPlan t S p).2 (h S a b c)⟩
  · rintro ⟨p, hw, h⟩
    exact ⟨toPlan p, (within_toPlan p n).1 hw, fun S a b c => (splits_toPlan t S p).1 (h S a b c)⟩

theorem forall_not_settleableFrom_iff : type_of% @Cascade.Settling.Obstructions.forall_not_settleableFrom_iff := by
  intro X Y ι O Q R t acc nxt q Γ hf
  simp only [settleableFrom_iff, mention_eq]
  have trap : (∃ C : Set (Q × Set X), (q, Γ) ∈ C ∧ ∀ s ∈ C, s.2 ∉ answers (reply R) ∧
      ∀ i ∈ acc s.1, ∃ o, (nxt s.1 i o, Cascade.Settling.cell t s.2 i o) ∈ C) ↔
        ¬ Cov (course (look t) acc nxt) {p | p.2 ∈ answers (reply R)} (q, Γ) := by
    rw [not_cov_iff]
    refine exists_congr fun C => and_congr_right fun _ => forall₂_congr fun s _ => and_congr_right fun _ => ?_
    constructor
    · rintro h _ ⟨i, hi, -, rfl⟩
      obtain ⟨o, ho⟩ := h i hi
      rw [cell_eq] at ho; exact ⟨_, ⟨o, rfl⟩, ho⟩
    · intro h i hi
      obtain ⟨_, ⟨o, rfl⟩, ho⟩ := h _ ⟨i, hi, exact_open _ _ _ _, rfl⟩
      exact ⟨o, by rw [cell_eq]; exact ho⟩
  rw [trap, ← not_exists, not_iff_not]
  cases isEmpty_or_nonempty Y with
  | inr _ =>
    refine (cov_iff_exists ?_).symm
    rintro s _ ⟨i, hi, -, rfl⟩
    refine ((hf s.1 i hi).image fun o => (nxt s.1 i o, post (look t) i o s.2)).subset ?_
    rintro _ ⟨⟨o, rfl⟩, hn⟩
    refine ⟨o, by_contra fun ho => hn ?_, rfl⟩
    refine mem_answers_reply.2 ⟨Classical.arbitrary Y, fun x hx => (ho ?_).elim⟩
    change x ∈ post (look t) i o s.2 at hx
    rw [post_look] at hx; exact ⟨x, hx.2⟩
  | inl _ =>
    have none (p : Q × Set X) : p ∉ {p : Q × Set X | p.2 ∈ answers (reply R)} := fun h =>
      (mem_answers_reply.1 h).elim fun y _ => isEmptyElim y
    cases isEmpty_or_nonempty O with
    | inl _ => exact (cov_iff_exists fun s _ ⟨i, hi, _, h⟩ => by rw [h, Set.range_eq_empty]; simp).symm
    | inr _ =>
      have no : ¬ Cov (course (look t) acc nxt) {p | p.2 ∈ answers (reply R)} (q, Γ) :=
        not_cov_iff.2 ⟨Set.univ, trivial, fun s _ => ⟨none s, by
          rintro _ ⟨i, hi, -, rfl⟩; exact ⟨_, ⟨Classical.arbitrary O, rfl⟩, trivial⟩⟩⟩
      exact iff_of_false (fun ⟨n, h⟩ => no h.cov) no

/-- Waiting for a test that recurs, by doing whatever is at hand. -/
theorem settleableOn_of_recurs : type_of% @Cascade.Settling.Remedies.settleableOn_of_recurs := by
  intro X Y ι O R t T U n Γ W m hT hU hm hs
  rw [settleable_iff] at hs
  refine settleableFrom_iff.2 (CovIn.mono_left hm ?_)
  let B : (ℕ → Set ι) × Set X → Set X → Prop := fun p Δ =>
    p.2 ⊆ Δ ∧ (∀ d, (p.1 d).Nonempty) ∧ ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ p.1 (d + w)
  refine CovIn.follow (B := B) (fun p Δ hB hΔ => answers_down _ hB.1 hΔ) ?_ (s := Γ) ⟨subset_rfl, hT, hU⟩ hs
  rintro ⟨T', Δ'⟩ Δ _ hB ⟨i, hi, -, rfl⟩
  have adv {T' : ℕ → Set ι} {Δ'' Δ' : Set X} (h : Δ'' ⊆ Δ') (hB : B (T', Δ') Δ) : B (fun d => T' (d + 1), Δ'') Δ :=
    ⟨h.trans hB.1, fun d => hB.2.1 _, fun j hj d => by
      obtain ⟨w, hw, h⟩ := hB.2.2 j hj (d + 1)
      exact ⟨w, hw, by rwa [Nat.add_right_comm] at h⟩⟩
  have wait : ∀ (w : ℕ) (T' : ℕ → Set ι) (Δ' : Set X), B (T', Δ') Δ → i ∈ T' w →
      CovIn (course (look t) (fun T : ℕ → Set ι => T 0) fun T _ _ d => T (d + 1))
        {p' | ∃ u ∈ Set.range fun o => post (look t) i o Δ, B p' u} (w + 1) (T', Δ') := by
    intro w
    induction w with
    | zero =>
      refine fun T' Δ' hB h => .inr ⟨_, ⟨i, h, exact_open _ _ _ _, rfl⟩, ?_⟩
      rintro _ ⟨o, rfl⟩
      exact ⟨_, ⟨o, rfl⟩, post_mono _ _ _ hB.1, (adv subset_rfl hB).2⟩
    | succ w ih =>
      intro T' Δ' hB h
      obtain ⟨j, hj⟩ := hB.2.1 0
      refine .inr ⟨_, ⟨j, hj, exact_open _ _ _ _, rfl⟩, ?_⟩
      rintro _ ⟨o, rfl⟩
      exact ih _ _ (adv (by rw [post_look]; exact Set.sep_subset _ _) hB) h
  obtain ⟨w, hw, h⟩ := hB.2.2 i hi 0
  exact (wait w T' Δ' hB (by simpa using h)).mono_left (by omega)

/-! ## Adapters: exact acts that alter the situation -/

theorem lasting_eq (eff : E → X → X) (I : Issue X) : lasting eff I = Lasting (blindly eff) I :=
  Set.ext fun Γ => ⟨fun h w o => by rw [post_blindly]; exact h w, fun h w => by have := h w (); rwa [post_blindly] at this⟩

theorem after_eq (eff : E → X → X) : Cascade.Inquiry.DisturbingTests.AdaptivePlans.after eff = after eff := rfl

theorem fut_iff {eff : E → X → X} {f : X → A} {x y : X} : Fut (fun z e => eff e z) f Set.univ x y ↔ Alike eff f x y :=
  ⟨fun h u => h u fun _ _ => trivial, fun h u _ => h u⟩

section
variable (M : Model X E O)

theorem run_eq (t : Cascade.Inquiry.DisturbingTests.AdaptivePlans.Tree E O) (x : X) :
    M.run t x = ((toPlan t).trace M.read M.effect x).map Prod.snd ∧
      M.asks t x = ((toPlan t).trace M.read M.effect x).map Prod.fst := by
  induction t generalizing x with
  | done => exact ⟨rfl, rfl⟩
  | ask e k ih => exact ⟨congrArg (_ :: ·) (ih _ _).1, congrArg (_ :: ·) (ih _ _).2⟩

theorem run_preset (w : List E) (x : X) : M.run (preset w) x = readings M.read M.effect w x ∧ M.asks (preset w) x = w := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons e w ih => exact ⟨congrArg (_ :: ·) (ih _).1, congrArg (_ :: ·) (ih _).2⟩

theorem settles_iff {F : Set X} {f : X → A} {t : Cascade.Inquiry.DisturbingTests.AdaptivePlans.Tree E O} :
    M.SettlesPresent F (lasting M.effect (partIssue f)) t ↔ ∀ x ∈ F, ∀ y ∈ F, M.run t x = M.run t y →
      Alike M.effect f (M.final (M.asks t x) x) (M.final (M.asks t y) y) := by
  rw [lasting_eq, part_eq, lasting_blindly]
  refine forall₂_congr fun x hx => ?_
  have hne : (M.presentCell F t x).Nonempty := ⟨_, x, ⟨hx, rfl⟩, rfl⟩
  rw [mem_told_of_nonempty hne]
  constructor
  · exact fun h y hy e => congrFun (h _ ⟨x, ⟨hx, rfl⟩, rfl⟩ _ ⟨y, ⟨hy, e.symm⟩, rfl⟩)
  · rintro h _ ⟨a, ⟨ha, ea⟩, rfl⟩ _ ⟨b, ⟨hb, eb⟩, rfl⟩
    exact funext fun u => (h a ha ea.symm u).symm.trans (h b hb eb.symm u)

theorem deals_iff {f : X → A} {v : List E} {x y : X} : (M.run (preset v) x = M.run (preset v) y →
    Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v y)) ↔ Deals M.read M.effect f v x y := by
  rw [(run_preset M v x).1, (run_preset M v y).1, fut_iff]; rfl

theorem settles_preset_iff {F : Set X} {f : X → A} {w : List E} :
    M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) ↔ ∀ x ∈ F, ∀ y ∈ F, Deals M.read M.effect f w x y := by
  rw [settles_iff]
  refine forall₄_congr fun x _ y _ => ?_
  rw [(run_preset M w x).2, (run_preset M w y).2, (run_preset M w x).1, (run_preset M w y).1]; rfl
end

/-! ## What lasts -/

theorem lasting_partIssue : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.lasting_partIssue := by
  intro X E eff A f
  rw [lasting_eq, part_eq, part_eq, lasting_blindly]; rfl

theorem mem_lasting_partIssue_iff : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.mem_lasting_partIssue_iff := by
  intro X E eff A f S hS
  rw [lasting_eq, part_eq, lasting_blindly, mem_told_of_nonempty hS]
  exact forall₄_congr fun x _ y _ => funext_iff.trans fut_iff.symm

theorem exists_lasting_partIssue_length_le :
    type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model.exists_lasting_partIssue_length_le := by
  intro X E O M F A f hF hcl h
  lift F to Finset X using hF
  obtain ⟨w, hw, hd⟩ := exists_list (read := M.read) (eff := M.effect) (f := f) hcl
    fun x hx y hy => (h x hx y hy).imp fun v => (deals_iff M).1
  exact ⟨w, by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hw, (settles_preset_iff M).2 hd⟩

theorem exists_lasting_partIssue_iff_pairs :
    type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model.exists_lasting_partIssue_iff_pairs := by
  intro X E O M F A f hF hcl
  constructor
  · rintro ⟨t, ht⟩ x hx y hy
    rw [settles_iff] at ht
    refine ⟨M.asks t x, (deals_iff M).2 fun hr => ?_⟩
    rw [(run_eq M t x).2] at hr ⊢
    have e := Plan.trace_eq_of_readings (toPlan t) hr
    have := ht x hx y hy (by rw [(run_eq M t x).1, (run_eq M t y).1, e])
    rwa [(run_eq M t x).2, (run_eq M t y).2, e] at this
  · intro h
    obtain ⟨w, -, hw⟩ := exists_lasting_partIssue_length_le hF hcl h
    exact ⟨_, hw⟩

/-- Forgetting is the case of acts that read nothing. -/
theorem exists_forgetting_class_iff : type_of% @Cascade.State.Observation.ResetWords.exists_forgetting_class_iff := by
  intro S A O _ act f
  have hr (w : List A) (s s' : S) : readings (fun _ _ => ()) act w s = readings (fun _ _ => ()) act w s' :=
    List.ext_getElem (by rw [length_readings, length_readings]) fun _ _ _ => rfl
  have hd (w : List A) (s s' : S) : Deals (fun _ _ => ()) act f w s s' ↔
      ∀ u, f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s) =
        f (Cascade.Inquiry.DisturbingTests.AdaptivePlans.after act (w ++ u) s') := by
    refine (forall_prop_of_true (hr w s s')).trans (forall_congr' fun u => ?_)
    rw [← after_append, ← after_append]; rfl
  simp only [← hd]
  constructor
  · exact fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩
  · intro h
    have := Fintype.ofFinite S
    obtain ⟨w, hw, hd⟩ := exists_list (F := Finset.univ) (fun _ _ _ => Finset.mem_univ _) fun x _ y _ => h x y
    refine ⟨w, ?_, fun s s' => hd s (Finset.mem_univ _) s' (Finset.mem_univ _)⟩
    rw [Nat.card_eq_fintype_card]
    refine hw.trans (le_of_eq ?_)
    rw [Finset.card_univ]; ring

theorem not_preserved : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.Covered.not_preserved := by
  intro h
  have := h (some true) {(true, true, true), (false, false, false)} (by
    rw [part_eq, mem_told]; rintro _ (rfl | rfl) _ (rfl | rfl) <;> rfl)
  have h2 := h (some false) {(true, true, true), (false, false, false)} (by
    rw [part_eq, mem_told]; rintro _ (rfl | rfl) _ (rfl | rfl) <;> rfl)
  rw [part_eq, mem_told] at h2
  exact absurd (h2 _ ⟨_, .inl rfl, rfl⟩ _ ⟨_, .inr rfl, rfl⟩) (by decide)

/-! ## An outside client: organizations that lose links -/

section
open Cascade Cascade.FinHigraph Cascade.Reference Cascade.Organization.Occupancy.LosingLinks
variable {I ε : Type}

/-- With no link in effect, only constituents reach. -/
theorem no_links {O : Org} {X ℓ b : ℕ} (h : (inEffect O ∅).holds (.reaches X ℓ) b) : O.atoms.constituent X b := by
  classical
  obtain ⟨h, y, a, h1, h2, h3, k, -, w⟩ := h
  cases w with
  | nil => exact ⟨h, y, h3, h1, h2⟩
  | snoc _ he => exact absurd (Finset.mem_filter.1 (Finset.mem_toList.1 he)).2 (Set.notMem_empty _)

/-- The change that acts imposed outside the states at or below `m` cannot see. -/
def unlink [Preorder I] (m : I) (x : Links I × ℕ) : Links I × ℕ := (⟨x.1.org, fun i => {a | a ∈ x.1.on i ∧ ¬ i ≤ m}⟩, x.2)

theorem imposes_of_lasting : type_of% @Cascade.Organization.Occupancy.LosingLinks.imposes_of_lasting := by
  intro I ε _ st key move loses B t j X ℓ b ht x hx hc e he hr
  by_contra hn
  push Not at hn
  let M := probing st key move loses
  have hu : ∀ e' ∈ {e' | ¬ st e' ≤ st e}, ∀ z, M.read e' (unlink (st e) z) = M.read e' z ∧
      M.effect e' (unlink (st e) z) = unlink (st e) (M.effect e' z) := by
    intro e' he' z
    have hon : (unlink (st e) z).1.on (st e') = z.1.on (st e') := Set.ext fun a => and_iff_left he'
    have hr : M.read e' (unlink (st e) z) = M.read e' z := by
      change (inEffect z.1.org ((unlink (st e) z).1.on (st e'))).holds _ _ = _; rw [hon]; rfl
    refine ⟨hr, Prod.ext ?_ (congrArg (move e' · z.2) hr)⟩
    change (⟨z.1.org, _⟩ : Links I) = ⟨z.1.org, _⟩
    congr 1; funext i; ext a
    change (a ∈ (unlink (st e) z).1.on i ∧ (loses e' → a ∈ (unlink (st e) z).1.on (st e'))) ↔ _
    rw [hon]
    change (a ∈ z.1.on i ∧ ¬ i ≤ st e) ∧ _ ↔ (a ∈ z.1.on i ∧ (loses e' → a ∈ z.1.on (st e'))) ∧ ¬ i ≤ st e
    tauto
  have hA : ∀ a ∈ (toPlan t).trace M.read M.effect x, a.1 ∈ {e' | ¬ st e' ≤ st e} := fun a ha =>
    hn a.1 (by rw [(run_eq _ t x).2]; exact List.mem_map_of_mem ha)
  obtain ⟨h1, h2⟩ := Plan.unseen (unlink (st e)) hu (toPlan t) x hA
  have hm : unlink (st e) x ∈ family I B :=
    ⟨hx.1, fun _ _ h _ ha => ⟨hx.2.1 h ha.1, fun h' => ha.2 (h.trans h')⟩, hx.2.2⟩
  have fin (z : Links I × ℕ) : M.final (M.asks t z) z = (toPlan t).final M.read M.effect z := by
    rw [Plan.final_eq, (run_eq M t z).2]; rfl
  have same := (settles_iff M).1 ht x hx _ hm (by rw [(run_eq M t _).1, (run_eq M t _).1, h1]) [e]
  rw [fin, fin, h2] at same
  have app : M.final (M.asks t x ++ [e]) x = M.effect e ((toPlan t).final M.read M.effect x) := by
    rw [← fin]; exact after_append _ _ _
  dsimp only at hr
  change (inEffect (M.final (M.asks t x ++ [e]) x).1.org ((M.final (M.asks t x ++ [e]) x).1.on j)).holds _ b at hr
  rw [app] at hr
  have org (p : Plan ε Prop) (z : Links I × ℕ) (c : ℕ) :
      (p.final M.read M.effect z).1.org.atoms.constituent X c ↔ z.1.org.atoms.constituent X c := by
    induction p generalizing z with
    | stop => rfl
    | ask e k ih => exact (ih _ _).trans Iff.rfl
  rw [← org (toPlan t)] at hc
  generalize (toPlan t).final M.read M.effect x = z at same hr hc
  have hr' := (iff_of_eq same).1 hr
  have hoff : (M.effect e (unlink (st e) z)).1.on j = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun a ha => (ha.2 he).2 le_rfl
  change (inEffect z.1.org ((M.effect e (unlink (st e) z)).1.on j)).holds (.reaches X ℓ) b at hr'
  rw [hoff] at hr'
  exact hc (no_links hr')

theorem after_losing (st : ε → I) (key : ε → Key) (w : List ε) (x : Links I × ℕ) : after (losing st key).effect w x =
    (⟨x.1.org, fun i => {a | a ∈ x.1.on i ∧ ∀ e ∈ w, a ∈ x.1.on (st e)}⟩, x.2) := by
  induction w generalizing x with
  | nil => simp
  | cons e w ih =>
    rw [after_cons, ih]
    refine Prod.ext ?_ rfl
    change (⟨x.1.org, _⟩ : Links I) = ⟨x.1.org, _⟩
    congr 1; funext i; ext a
    simp only [Set.mem_ofPred_eq, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2 trivial, fun e he => (h3 e he).1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, fun _ => h2⟩, fun e he => ⟨h3 e he, fun _ => h2⟩⟩

theorem lasting_of_all : type_of% @Cascade.Organization.Occupancy.LosingLinks.lasting_of_all := by
  intro I ε st key _ w hw X ℓ b e₀ h₀
  refine (settles_preset_iff _).2 fun x hx y hy hr u => ?_
  have hr := (readings_append_inj hr).2
  simp only [readings, List.cons.injEq, and_true] at hr
  have val (z : Links I × ℕ) (hz : z.2 = b) : (losing st key).read e₀ (after (losing st key).effect w z) =
      (inEffect z.1.org {a | a ∈ z.1.on (st e₀) ∧ ∀ e ∈ w, a ∈ z.1.on (st e)}).holds (.reaches X ℓ) b := by
    rw [after_losing, ← h₀, ← hz]; rfl
  have val' (z : Links I × ℕ) : (fun x : Links I × ℕ => (inEffect x.1.org (x.1.on (st e₀))).holds (.reaches X ℓ) b)
      (after (losing st key).effect u (after (losing st key).effect (w ++ [e₀]) z)) =
        (inEffect z.1.org {a | a ∈ z.1.on (st e₀) ∧ ∀ e ∈ w, a ∈ z.1.on (st e)}).holds (.reaches X ℓ) b := by
    rw [← after_append, after_losing]
    change (inEffect z.1.org _).holds _ _ = _
    congr 2; ext a
    exact and_congr_right fun _ => ⟨fun h e he => h e (by simp [he]), fun h e _ => h e (hw e)⟩
  exact (val' x).trans ((val x hx.2.2).symm.trans (hr.trans ((val y hy.2.2).trans (val' y).symm)))
end

end B1
