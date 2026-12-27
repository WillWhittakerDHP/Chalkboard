import Compare

/-! # The sample, second part: settling, and tests that change their subject -/

set_option autoImplicit false
namespace B4.Compare
open Inquiry.Resolution B4

section Settling
open Cascade.Settling Cascade.Settling.Remedies
variable {X Y ι O Q : Type}

theorem settleableOn_of_recurs {R : X → Y → Prop} {t : ι → X → O} {T : ℕ → Set ι} {U : Set ι} {n : ℕ} {Γ : Set X}
    {W m : ℕ} (hT : ∀ d, (T d).Nonempty) (hU : ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w)) (hm : n * (W + 1) ≤ m)
    (h : Settleable R t U n Γ) : SettleableOn R t T m Γ := by
  classical
  -- the timetables that satisfy the hypotheses are closed under passing a visit
  let P (T : ℕ → Set ι) : Prop := (∀ d, (T d).Nonempty) ∧ ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w)
  have key := from_of_wait (R := R) (t := t) (Γ := Γ) (n := n) (U := U) (W := W) (Q := {T // P T})
    (acc := fun T => T.1 0) (next := fun T _ _ => ⟨fun d => T.1 (d + 1), fun d => T.2.1 _, fun i hi d => by
      simpa only [Nat.add_right_comm] using T.2.2 i hi (d + 1)⟩) (q := ⟨T, hT, hU⟩)
    (fun T i => sInf {w | i ∈ T.1 w})
    (fun T i hi h => by
      have : sInf {w | i ∈ T.1 w} ∈ {w | i ∈ T.1 w} := Nat.sInf_mem ((T.2.2 i hi 0).imp fun w hw => by simpa using hw.2)
      rwa [h] at this)
    (fun T i hi k h => ⟨_, (T.2.1 0).some_mem, fun _ => Nat.sInf_le (by
      have : sInf {w | i ∈ T.1 w} ∈ {w | i ∈ T.1 w} := Nat.sInf_mem ((T.2.2 i hi 0).imp fun w hw => by simpa using hw.2)
      rwa [h] at this)⟩)
    (fun T i hi => let ⟨w, hw, hi⟩ := T.2.2 i hi 0; (Nat.sInf_le (by simpa using hi)).trans hw) h
  have forget : ∀ n (T : {T // P T}) (Γ : Set X), SettleableFrom R t (fun T : {T // P T} => T.1 0)
      (fun T _ _ => ⟨fun d => T.1 (d + 1), fun d => T.2.1 _, fun i hi d => by
        simpa only [Nat.add_right_comm] using T.2.2 i hi (d + 1)⟩) T n Γ → SettleableOn R t T.1 n Γ := by
    intro n
    induction n with
    | zero => exact fun _ _ h => from_zero.2 (from_zero.1 h)
    | succ n ih => exact fun T Γ h => from_succ.2 ((from_succ.1 h).imp_right fun ⟨i, hi, h⟩ => ⟨i, hi, fun o => ih _ _ (h o)⟩)
  exact from_mono subset_rfl (fun _ => subset_rfl) hm subset_rfl (forget _ _ _ key)

theorem exists_report_zero_iff_cover [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X)
    (k : ℕ∞) : (∃ (β : Type) (f : X → β), ReportSuffices R t A 0 Γ f ∧ (f '' Γ).encard ≤ k) ↔
      ∃ S : Set Y, S.encard ≤ k ∧ ∀ x ∈ Γ, ∃ y ∈ S, R x y := by
  simp only [ReportSuffices, fixed_zero]
  constructor
  · rintro ⟨β, f, hf, hk⟩
    choose y hy using hf
    exact ⟨y '' (f '' Γ), (Set.encard_image_le _ _).trans hk, fun x hx => ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy _ x ⟨hx, rfl⟩⟩⟩
  · rintro ⟨S, hk, hS⟩
    choose! f hfS hf using hS
    exact ⟨Y, f, fun b => ⟨b, by rintro x ⟨hx, rfl⟩; exact hf x hx⟩,
      (Set.encard_le_encard (Set.image_subset_iff.2 hfS)).trans hk⟩

variable {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} {k : ℕ∞}

theorem residue_le_iff : residue R t A n Γ ≤ k ↔ Settleable (orAmong R k) t A n Γ := by
  have hne : {k | Settleable (orAmong R k) t A n Γ}.Nonempty :=
    ⟨⊤, .done (.inr Γ), by cases n <;> trivial, fun x hx => ⟨hx, le_top⟩⟩
  exact ⟨fun h => fixed_mono (fun Δ hΔ => mem_orAmong.2 ((mem_orAmong.1 hΔ).imp_right (·.trans h))) subset_rfl le_rfl
    subset_rfl (csInf_mem hne), fun h => sInf_le h⟩

theorem residue_eq_zero_iff [Nonempty Y] : residue R t A n Γ = 0 ↔ Settleable R t A n Γ := by
  have h : mentionSome (orAmong R 0) = mentionSome R := Set.ext fun Δ => mem_orAmong.trans (or_iff_left_of_imp fun h => by
    obtain rfl := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 h)
    exact ⟨Classical.arbitrary Y, fun _ h => h.elim⟩)
  rw [← nonpos_iff_eq_zero, residue_le_iff]
  exact ⟨fixed_mono h.subset subset_rfl le_rfl subset_rfl, fixed_mono h.superset subset_rfl le_rfl subset_rfl⟩

theorem settleable_iff_no_obstruction [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑A : Set ι) n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (↑A : Set ι) Δ → Δ ∈ mentionSome R :=
  ⟨fun ⟨n, h⟩ _ hΔ hne hs => by_contra fun hn => not_fixed_of_inseparable hΔ hne hs hn n h,
    fun h => ⟨_, fixed_card_of_inseparable A h⟩⟩

theorem forall_not_settleableFrom_iff {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q}
    (h : ∀ q, ∀ i ∈ acc q, (Set.range (t i)).Finite) : (∀ n, ¬ SettleableFrom R t acc next q n Γ) ↔
      ∃ C : Set (Q × Set X), (q, Γ) ∈ C ∧
        ∀ s ∈ C, s.2 ∉ mentionSome R ∧ ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, cell t s.2 i o) ∈ C := by
  refine ⟨fun hn => ⟨{s | ∀ n, ¬ SettleableFrom R t acc next s.1 n s.2}, hn, fun s hs =>
    ⟨fun hm => hs 0 (from_of_mem hm), fun i hi => ?_⟩⟩, fun ⟨C, hq, hC⟩ n => ?_⟩
  · by_contra! hc
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hc
    obtain ⟨n, hn⟩ := from_of_forall_cell hi (h _ i hi) hc
    exact hs n hn
  · exact not_from_of_trap (C := fun _ => C) (fun _ s hs => (hC s hs).1)
      (fun _ s hs i hi => ((hC s hs).2 i hi).imp fun _ h => ⟨_, subset_rfl, h⟩) hq subset_rfl

theorem settleable_iff_exists_splitOnRoute [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Settleable R t A n Γ ↔
      ∃ τ : Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree ι O Unit, τ.Within A n ∧
        ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → Cascade.Choice.Transversal.Allowance.splitOnRoute t τ S :=
  exists_tree_iff

open Classical in
theorem not_settleable_indicators {X : Type} {n : ℕ} {S : Finset X} (h : n + 1 < S.card) :
    ¬ Settleable Eq (fun (p : X → Bool) x => p x) (Set.range fun a x => decide (x = a)) n (S : Set X) := by
  rw [fixed_iff]
  refine not_from_of_trap (C := fun k => {s | ∃ T : Finset X, k + 1 < T.card ∧ s.2 = T}) ?_ ?_ ⟨S, h, rfl⟩ subset_rfl
  · rintro k s ⟨T, hT, hs⟩ ⟨y, hy⟩
    rw [hs] at hy
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
    exact hab ((hy a ha).trans (hy b hb).symm)
  · rintro k ⟨-, _⟩ ⟨T, hT, rfl⟩ _ ⟨a, rfl⟩
    refine ⟨false, _, ?_, T.erase a, ?_, rfl⟩
    · exact fun x hx => ⟨Finset.mem_of_mem_erase hx, by simpa using Finset.ne_of_mem_erase hx⟩
    · have := Finset.pred_card_le_card_erase (s := T) (a := a); omega

theorem settleable_one_iff (J : Set (Fin 3)) : Settleable Cascade.Choice.Describability.Examples.DuplicatedCase.R
    Cascade.Choice.Describability.Examples.DuplicatedCase.t J 1 Set.univ ↔ 2 ∈ J := by
  open Cascade.Choice.Describability.Examples.DuplicatedCase in
  constructor
  · intro h
    by_contra hJ
    obtain ⟨y, hy⟩ | ⟨i, hi, hc⟩ := fixed_succ.1 h
    · exact absurd ((hy 0 trivial).trans (hy 1 trivial).symm) (by decide)
    obtain ⟨y, hy⟩ := fixed_zero.1 (hc 0)
    have key : ∀ i : Fin 3, i ≠ 2 → ∃ a b, t i a = 0 ∧ t i b = 0 ∧ c a ≠ c b := by decide
    obtain ⟨a, b, ha, hb, hab⟩ := key i fun e => hJ (e ▸ hi)
    exact hab ((hy a ⟨trivial, ha⟩).trans (hy b ⟨trivial, hb⟩).symm)
  · exact fun h => ⟨.ask 2 fun o => .done (c o), ⟨h, fun _ => trivial⟩, by rintro _ x ⟨-, rfl⟩; rfl⟩

open Cascade.Settling.Remedies.Examples.SharedVersusSeparateTests in
theorem shared_polarity :
    let H : Set Case2 := {c | c.2.2.1 = c.2.2.2}
    let t : Bool → Case2 → Bool × Bool := fun i c => if i then (xor c.1 c.2.1, false) else inst2 () c
    let Q : Case2 → Prop → Prop := fun c p => p ↔ c ∈ H
    Settleable R2 t {false} 1 H ∧ inst2 () '' H = Set.univ ∧ (∀ n, ¬ Settleable Q t {false} n Set.univ) ∧
      Settleable Q t Set.univ 2 Set.univ ∧ ∀ c, c ∈ H ↔ xor c.1 c.2.1 = xor (inst2 () c).1 (inst2 () c).2 := by
  intro H t Q
  have key : ∀ c : Case2, c ∈ H ↔ xor c.1 c.2.1 = xor (inst2 () c).1 (inst2 () c).2 := by
    simp only [H, Set.mem_ofPred_eq]; decide
  refine ⟨⟨.ask false fun o => .done (xor o.1 o.2), ⟨rfl, fun _ => trivial⟩, ?_⟩,
    Set.eq_univ_of_forall fun o => ⟨(o.1, o.2, false, false), rfl, by simp [inst2]⟩,
    not_fixed_of_inseparable (Δ := {(false, false, false, false), (false, true, false, true)}) (Set.subset_univ _)
      (Set.insert_nonempty ..) ?_ ?_,
    ⟨.ask false fun o => .ask true fun p => .done (p.1 = xor o.1 o.2),
      ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩, key⟩
  · rintro o c ⟨hc, rfl⟩
    exact ((key c).1 hc).symm
  · rintro _ rfl x (rfl | rfl) x' (rfl | rfl) <;> rfl
  · rintro ⟨p, hp⟩
    have := (hp _ (.inl rfl)).symm.trans (hp _ (.inr rfl))
    simp [H] at this
  · rintro o p c ⟨⟨-, rfl⟩, rfl⟩
    exact (key c).symm

theorem hull_does_not_update : ∃ F G : Set (Set Bool), Cascade.Family.hull F = Cascade.Family.hull G ∧
    F \ {{true}} ∈ mentionSome (fun S a => a ∈ S) ∧ G \ {{true}} ∉ mentionSome (fun S a => a ∈ S) ∧
    Cascade.Family.hull (F \ {{true}}) ≠ Cascade.Family.hull (G \ {{true}}) := by
  have hF : ({{false}, {true}} : Set (Set Bool)) \ {{true}} = {{false}} := by
    ext S; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, h ▸ by simp⟩⟩
  have h0 : (∅ : Set Bool) ∈ ({∅, {false}, {true}} : Set (Set Bool)) \ {{true}} :=
    ⟨by simp, (Set.singleton_ne_empty true).symm⟩
  refine ⟨{{false}, {true}}, {∅, {false}, {true}}, ?_, ?_, fun ⟨a, ha⟩ => ha ∅ h0, fun h => ?_⟩
  · exact Prod.ext (Set.ext fun b => by cases b <;> simp [Cascade.Family.hull])
      (Set.ext fun b => by cases b <;> simp [Cascade.Family.hull])
  · rw [hF]; exact ⟨false, by simp⟩
  · have e := (Set.ext_iff.1 (show ⋂₀ (({{false}, {true}} : Set (Set Bool)) \ {{true}}) =
      ⋂₀ ({∅, {false}, {true}} \ {{true}}) from congrArg Prod.fst h) false)
    rw [hF, Set.sInter_singleton] at e
    exact e.1 rfl ∅ h0
end Settling

section Disturbing
open Cascade.Inquiry.DisturbingTests.AdaptivePlans
open Cascade.Withdrawal.Ledgers.EntryLedger (Fut)
variable {X E Y A : Type} {eff : E → X → X} {M : Model X E Y} {F : Set X} {f : X → A}

theorem lasting_partIssue (f : X → A) : lasting eff (partIssue f) = partIssue fun x w => f (after eff w x) :=
  Set.ext fun S => by
    simp only [lasting, partIssue, Set.mem_ofPred_eq, Set.forall_mem_image, funext_iff]
    exact ⟨fun h => ⟨fun w => (h w).choose, fun x hx w => (h w).choose_spec hx⟩, fun ⟨a, h⟩ w => ⟨a w, fun x hx => h x hx w⟩⟩

theorem fut_iff {x y : X} : Fut (fun z e => eff e z) f Set.univ x y ↔ ∀ u, f (after eff u x) = f (after eff u y) :=
  forall_congr' fun _ => ⟨fun h => h fun _ _ => trivial, fun h _ => h⟩

theorem mem_lasting_partIssue_iff {S : Set X} (hS : S.Nonempty) : S ∈ lasting eff (partIssue f) ↔
    ∀ x ∈ S, ∀ y ∈ S, Fut (fun z e => eff e z) f Set.univ x y :=
  have : Nonempty A := ⟨f hS.some⟩
  (mem_lasting_iff (M := (⟨fun _ _ => (), eff⟩ : Model X E Unit))).trans
    (forall₂_congr fun _ _ => forall₂_congr fun _ _ => fut_iff.symm)

theorem exists_lasting_partIssue_length_le (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
      Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x')) :
    ∃ w : List E, (w.length : ℕ∞) ≤ F.encard * F.encard * (F.encard * F.encard) ∧
      M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) := by
  obtain ⟨w, hl, hw⟩ := exists_lasting_list hF hcl fun x hx y hy => (h x hx y hy).imp fun _ h hr => fut_iff.1 (h hr)
  have : F.ncard.choose 2 ≤ F.ncard * F.ncard := by simpa [sq] using Nat.choose_le_pow F.ncard 2
  refine ⟨w, ?_, hw⟩
  rw [← hF.cast_ncard_eq]
  exact_mod_cast hl.trans (Nat.mul_le_mul this this)

theorem exists_lasting_partIssue_iff_pairs (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) :
    (∃ t, M.SettlesPresent F (lasting M.effect (partIssue f)) t) ↔
      ∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
        Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x') :=
  ⟨fun ⟨_, h⟩ x hx y hy => (pairs_of_strategy h x hx y hy).imp fun _ h hr => fut_iff.2 (h hr),
    fun h => (exists_lasting_partIssue_length_le hF hcl h).imp' preset fun _ h => h.2⟩

theorem exists_forgetting_class_iff {S A O : Type} [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := exists_reset_class f h
  refine ⟨w, hl.trans ?_, hw⟩
  obtain hn | hn := Nat.eq_zero_or_pos (Nat.card S)
  · simp [hn]
  · calc (Nat.card S - 1) * (Nat.card S).choose 2 ≤ Nat.card S * Nat.card S ^ 2 :=
        Nat.mul_le_mul (Nat.sub_le ..) (Nat.choose_le_pow ..)
      _ = Nat.card S ^ 3 := by ring
      _ ≤ Nat.card S ^ 4 := Nat.pow_le_pow_right hn (by norm_num)

theorem not_preserved : ¬ Preserved Covered.model.effect (partIssue Covered.shown) := fun h => by
  -- the bit is covered in both states; choosing the other mode uncovers it
  obtain ⟨a, ha⟩ := h (some false) {(true, true, true), (true, false, true)}
    ⟨false, by rintro _ (rfl | rfl) <;> rfl⟩
  exact absurd ((ha _ ⟨_, .inl rfl, rfl⟩).trans (ha _ ⟨_, .inr rfl, rfl⟩).symm) (by decide)

open Cascade.Organization.Occupancy.LosingLinks Cascade.Reference
variable {I ε : Type}

/-- Partial: rests on `step_cut`, `cut_mem`, `reaches_none`. -/
theorem imposes_of_lasting [Preorder I] {st : ε → I} {key : ε → Key} {move : ε → Prop → ℕ → ℕ} {loses : ε → Prop}
    {B : Set ℕ} {t : Tree ε Prop} {j : I} {X ℓ b : ℕ}
    (ht : (probing st key move loses).SettlesPresent (family I B) (lasting (probing st key move loses).effect
      (partIssue fun x => (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b)) t)
    {x : Links I × ℕ} (hx : x ∈ family I B) (hc : ¬ x.1.org.atoms.constituent X b) {e : ε} (he : loses e)
    (hr : let y := (probing st key move loses).final ((probing st key move loses).asks t x ++ [e]) x
      (inEffect y.1.org (y.1.on j)).holds (.reaches X ℓ) b) :
    ∃ e' ∈ (probing st key move loses).asks t x, st e' ≤ st e := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, -, -, h3, h4⟩ := perform_congr (M := probing st key move loses) (M' := probing st key move loses)
    (ρ := fun t z z' => (∀ e' ∈ (probing st key move loses).asks t z, ¬ st e' ≤ st e) ∧ z' = cut (st e) z ∧
      ¬ z.1.org.atoms.constituent X b)
    (fun e' k z _ ⟨h, hz, ho⟩ => by
      subst hz
      simp only [Model.asks, List.forall_mem_cons] at h
      exact ⟨(step_cut h.1 z).1.symm, h.2, (step_cut h.1 z).2, ho⟩) ⟨hn, rfl, hc⟩
  have same := settles_lasting_iff.1 ht x hx _ (cut_mem hx) h1 [e]
  rw [h3] at same
  rw [show (probing st key move loses).final ((probing st key move loses).asks t x ++ [e]) x = (probing st key move
    loses).effect e ((probing st key move loses).final ((probing st key move loses).asks t x) x) from
    List.foldl_append ..] at hr
  have hr' := (iff_of_eq same).1 hr
  generalize (probing st key move loses).final ((probing st key move loses).asks t x) x = z at hr' h4
  have hoff : ((probing st key move loses).effect e (cut (st e) z)).1.on j = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun a ha => (ha.2 he).2 le_rfl
  change (inEffect z.1.org (((probing st key move loses).effect e (cut (st e) z)).1.on j)).holds (.reaches X ℓ) b at hr'
  rw [hoff] at hr'
  exact h4 (reaches_none.1 hr')

/-- Partial: rests on `final_losing`. -/
theorem lasting_of_all {st : ε → I} {key : ε → Key} [Preorder I] {w : List ε} (hw : ∀ e, e ∈ w) {X ℓ b : ℕ} {e₀ : ε}
    (h₀ : key e₀ = .reaches X ℓ) :
    (losing st key).SettlesPresent (family I {b}) (lasting (losing st key).effect
      (partIssue fun x => (inEffect x.1.org (x.1.on (st e₀))).holds (.reaches X ℓ) b)) (preset (w ++ [e₀])) := by
  refine list_settles_lasting_iff.2 fun x hx y hy h u => ?_
  -- once every test has been made no link can be lost any more, so the last reading is what every later state shows
  have val (z : Links I × ℕ) (hz : z ∈ family I {b}) (v : List ε) (hv : ∀ e, e ∈ v) :
      (let y := (losing st key).final v z; (inEffect y.1.org (y.1.on (st e₀))).holds (.reaches X ℓ) b) =
        (losing st key).read e₀ ((losing st key).final w z) := by
    rw [final_losing, final_losing]
    change _ = (inEffect z.1.org {a | _}).holds (key e₀) z.2
    rw [h₀, show z.2 = b from hz.2.2]
    simp only [hv, hw, forall_const]
  have fin (z : Links I × ℕ) : after (losing st key).effect u ((losing st key).final (w ++ [e₀]) z) =
      (losing st key).final (w ++ [e₀] ++ u) z := (List.foldl_append ..).symm
  rw [fin, fin]
  exact (val x hx _ (by simp [hw])).trans ((read_last h).trans (val y hy _ (by simp [hw])).symm)
end Disturbing
end B4.Compare
