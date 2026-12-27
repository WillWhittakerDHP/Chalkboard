import Further
import Compare2
import B5Rounds
set_option autoImplicit false
set_option linter.unusedVariables false
namespace A1
open Acts
variable {S X E O Y Z G Q : Type*}

/-! ## 1. What the parent stores -/

/-- A question uses only where acts are blocked: a two-place relation says as much. -/
theorem answers_eq_reply (T : Act X E O) : answers T = answers (reply fun x e => ∃ o, Reads T e x o) :=
  Set.ext fun _ => mem_answers_reply.symm

/-- B1's characterization of questions, with relations and no acts. -/
theorem down_iff_relation.{u} {X : Type u} {I : Set (Set X)} :
    (∀ S T, T ⊆ S → S ∈ I → T ∈ I) ↔ ∃ (Y : Type u) (R : X → Y → Prop), I = {S | ∃ y, ∀ x ∈ S, R x y} :=
  ⟨fun h => ⟨I, fun x S => x ∈ S.1, Set.ext fun S =>
      ⟨fun hS => ⟨⟨S, hS⟩, fun _ hx => hx⟩, fun ⟨U, hU⟩ => h _ _ hU U.2⟩⟩,
    by rintro ⟨Y, R, rfl⟩ S T h ⟨y, hy⟩; exact ⟨y, fun x hx => hy x (h hx)⟩⟩

/-- Grounds use only where acts are blocked. -/
theorem standing_eq_reply (T : Act X G O) (Γ : Set X) (C : Set G) :
    standing T Γ C = {x ∈ Γ | ∀ g ∈ C, ∃ o, Reads T g x o} := rfl

/-- A test is a relation: nothing is left of the change. -/
theorem still_iff {T : Act X E O} : Still T ↔ T = fun e x o x' => Reads T e x o ∧ x' = x := by
  constructor
  · intro h; funext e x o x'
    exact propext ⟨fun k => ⟨⟨_, k⟩, h _ _ _ _ k⟩, fun ⟨⟨y, k⟩, e'⟩ => by obtain rfl := h _ _ _ _ k; exact e' ▸ k⟩
  · intro h e x o x' k; rw [h] at k; exact k.2

/-- What an act shows uses only which situations can give one reading. -/
theorem shows_iff_share {T : Act X E O} {e : E} {Γ : Set X} {q : X → Z} :
    Shows T e Γ q ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, (∃ o, Reads T e x o ∧ Reads T e y o) → q x = q y :=
  ⟨fun h x hx y hy ⟨o, a, b⟩ => h o x hx y hy a b, fun h o x hx y hy a b => h x hx y hy ⟨o, a, b⟩⟩

/-- B1's inquiry, for every act (blocked, noisy, altering), is B5's `Win` at positions that are states. -/
theorem winIn_iff_B5 {T : Act X E O} {A : Set E} {I : Set (Set X)} : ∀ {n : ℕ} {Γ : Set X}, WinIn T A I n Γ ↔
    B5.Win (· ∈ I) (fun Γ => {e | e ∈ A ∧ Open T e Γ}) (fun Γ e o => post T e o Γ) n Γ
  | 0, _ => Iff.rfl
  | n + 1, Γ => winIn_succ.trans <| or_congr_right <| exists_congr fun e =>
      ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun o => winIn_iff_B5.1 (h.2.2 o)⟩, fun h => ⟨h.1.1, h.1.2, fun o => winIn_iff_B5.2 (h.2 o)⟩⟩

/-- Any reduction system whatever, written as an act: `none` is a finished situation. -/
def store (R : Red S) : Act (Option S) (Set S) (Option S) := fun U s o s' =>
  ∃ a, s = some a ∧ R a U ∧ s' = o ∧ ∀ u, o = some u → u ∈ U

/-- **The primitive stores everything.**  Every reduction system, with its costs, is inquiry by some act. -/
theorem covIn_iff_act (R : Red S) (G : Set S) : ∀ (n : ℕ) (s : S),
    CovIn R G n s ↔ WinIn (store R) Set.univ {Γ | ∀ a, some a ∈ Γ → a ∈ G} n {some s} := by
  intro n
  induction n with
  | zero => intro s; simp [WinIn, CovIn]
  | succ n ih =>
    intro s
    rw [winIn_succ]
    refine or_congr (by simp) (exists_congr fun U => ?_)
    have ho : Open (store R) U {some s} ↔ R s U := by
      constructor
      · intro h; obtain ⟨o, x', a, e, h, -⟩ := h _ rfl; cases e; exact h
      · rintro h _ rfl; exact ⟨none, none, s, rfl, h, rfl, by simp⟩
    rw [ho]
    refine ⟨fun ⟨h, k⟩ => ⟨trivial, h, ?_⟩, fun ⟨_, h, k⟩ => ⟨h, fun u hu => (ih u).2 ?_⟩⟩
    · rintro (_ | u)
      · refine CovIn.now ?_ n
        rintro a ⟨_, _, _, _, _, e, _⟩; cases e
      · by_cases hu : u ∈ U
        · refine winIn_restrict (Γ := {some u}) (I := {Γ | ∀ a, some a ∈ Γ → a ∈ G}) (fun _ _ h k a ha => k a (h ha)) ?_ ((ih u).1 (k u hu))
          rintro _ ⟨_, _, _, _, _, rfl, _⟩; rfl
        · refine CovIn.now ?_ n
          rintro a ⟨_, _, _, _, _, _, h⟩; exact (hu (h u rfl)).elim
    · convert k (some u) using 1
      ext x; constructor
      · rintro rfl; exact ⟨_, rfl, s, rfl, h, rfl, by rintro _ ⟨⟩; exact hu⟩
      · rintro ⟨_, _, _, _, _, rfl, _⟩; rfl

/-- So the public position is not a second datum: put it, with the state, into the situation. -/
theorem course_iff_act (T : Act X E O) (acc : Q → Set E) (nxt : Q → E → O → Q) (I : Set (Set X)) (n : ℕ) (q : Q)
    (Γ : Set X) : CovIn (course T acc nxt) {p | p.2 ∈ I} n (q, Γ) ↔
      WinIn (store (course T acc nxt)) Set.univ {Δ | ∀ p, some p ∈ Δ → p.2 ∈ I} n {some (q, Γ)} :=
  covIn_iff_act _ _ _ _

/-! ## 2. Acts in turn: B1's composite misses a refusal; a corrected one makes every plan an act -/

/-- `true` scrambles the situation, `false` is refused at `false`. -/
def slip : Act Bool Bool Unit := fun e x _ y => e = true ∨ (x = true ∧ y = x)

/-- **Acts in turn, as B1 defines them, settle what no plan of the same acts settles.** -/
theorem next_unsound : WinIn (next slip slip) {(true, false)} (told id) 1 Set.univ ∧
    ¬ Win slip (told id) Set.univ := by
  constructor
  · refine winIn_succ.2 (.inr ⟨_, rfl, fun x _ => ⟨((), ()), true, true, .inl rfl, .inr ⟨rfl, rfl⟩⟩, fun o => ?_⟩)
    refine mem_answers_reply.2 ⟨true, ?_⟩
    rintro x ⟨_, _, y, _, h⟩
    rcases h with h | ⟨h, h'⟩
    · cases h
    · exact h'.trans h
  · refine not_cov_iff.2 ⟨{Set.univ}, rfl, ?_⟩
    rintro _ rfl
    refine ⟨fun h => by simpa using mem_told.1 h true trivial false trivial, ?_⟩
    rintro _ ⟨e, -, ho, rfl⟩
    refine ⟨_, ⟨(), rfl⟩, Set.eq_univ_of_forall fun x => ⟨x, trivial, ?_⟩⟩
    cases e with
    | true => exact .inl rfl
    | false => obtain ⟨_, _, h | h⟩ := ho false trivial <;> simp at h

/-- The plan `p`, begun at `x`, can never be refused, whatever is read and however the situation changes. -/
def Safe (T : Act X E O) : Plan E O → X → Prop
  | .stop, _ => True
  | .ask e k, x => (∃ o y, T e x o y) ∧ ∀ o y, T e x o y → Safe T (k o) y

def Runs (T : Act X E O) : Plan E O → X → List O → X → Prop
  | .stop, x, l, x' => l = [] ∧ x' = x
  | .ask e k, x, l, x' => ∃ o y l', l = o :: l' ∧ T e x o y ∧ Runs T (k o) y l' x'

/-- A plan of any acts, as one act: blocked where some way of its going may be refused. -/
def planned (T : Act X E O) : Act X (Plan E O) (List O) := fun p x l x' => Safe T p x ∧ Runs T p x l x'

theorem Safe.runs {T : Act X E O} : ∀ {p : Plan E O} {x : X}, Safe T p x → ∃ l x', Runs T p x l x'
  | .stop, x, _ => ⟨[], x, rfl, rfl⟩
  | .ask e k, x, ⟨⟨o, y, h⟩, hs⟩ => let ⟨l, x', r⟩ := (hs o y h).runs; ⟨o :: l, x', o, y, l, rfl, h, r⟩

theorem open_planned {T : Act X E O} {p : Plan E O} {Γ : Set X} : Open (planned T) p Γ ↔ ∀ x ∈ Γ, Safe T p x :=
  forall₂_congr fun x _ => ⟨fun ⟨_, _, h, _⟩ => h, fun h => let ⟨l, x', r⟩ := h.runs; ⟨l, x', h, r⟩⟩

/-- **A plan is an act, for every act.** -/
theorem leads_iff_planned {T : Act X E O} {I : Set (Set X)} (hI : Down I) (h0 : ∅ ∈ I) :
    ∀ (p : Plan E O) (Γ : Set X), p.Leads T I Γ ↔ Open (planned T) p Γ ∧ ∀ l, post (planned T) p l Γ ∈ I
  | .stop, Γ => by
    rw [open_planned]
    refine ⟨fun h => ⟨fun _ _ => trivial, fun l => hI ?_ h⟩, fun h => hI ?_ (h.2 [])⟩
    · rintro _ ⟨x, hx, -, -, rfl⟩; exact hx
    · exact fun x hx => ⟨x, hx, trivial, rfl, rfl⟩
  | .ask e k, Γ => by
    simp only [Plan.Leads, leads_iff_planned hI h0 (k _), open_planned]
    constructor
    · rintro ⟨ho, h⟩
      refine ⟨fun x hx => ⟨ho x hx, fun o y hy => (h o).1 y ⟨x, hx, hy⟩⟩, ?_⟩
      rintro (_ | ⟨o, l⟩)
      · refine hI ?_ h0; rintro _ ⟨_, _, _, _, _, _, h, _⟩; cases h
      · refine hI ?_ ((h o).2 l)
        rintro z ⟨x, hx, hs, _, y, _, e, hy, r⟩
        cases e; exact ⟨y, ⟨x, hx, hy⟩, hs.2 _ _ hy, r⟩
    · rintro ⟨hs, h⟩
      refine ⟨fun x hx => (hs x hx).1, fun o => ⟨?_, fun l => hI ?_ (h (o :: l))⟩⟩
      · rintro y ⟨x, hx, hy⟩; exact (hs x hx).2 o y hy
      · rintro z ⟨y, ⟨x, hx, hy⟩, -, r⟩; exact ⟨x, hx, hs x hx, o, y, l, rfl, hy, r⟩

theorem cov_down {T : Act X E O} {A : Set E} {I : Set (Set X)} (hI : Down I) : Down {Γ | Cov (steps T A) I Γ} := by
  intro Γ Δ h hc
  change Cov _ _ _ at hc
  change Cov _ _ _
  induction hc generalizing Δ with
  | goal hg => exact .goal (hI h hg)
  | step U hU _ ih =>
    obtain ⟨e, he, ho, rfl⟩ := hU
    refine .step _ ⟨e, he, fun x hx => ho x (h hx), rfl⟩ ?_
    rintro _ ⟨o, rfl⟩; exact ih _ ⟨o, rfl⟩ (post_mono T e o h)

theorem cov_of_leads {T : Act X E O} {I : Set (Set X)} : ∀ (p : Plan E O) (Γ : Set X),
    p.Leads T {Γ | Win T I Γ} Γ → Win T I Γ
  | .stop, _, h => h
  | .ask e k, Γ, ⟨ho, h⟩ => .step _ ⟨e, trivial, ho, rfl⟩ (by rintro _ ⟨o, rfl⟩; exact cov_of_leads (k o) _ (h o))

/-- **Closed under planning.**  Allowing whole plans as single acts settles exactly what was settled before. -/
theorem win_planned_iff {T : Act X E O} {I : Set (Set X)} (hI : Down I) (h0 : ∅ ∈ I) {Γ : Set X} :
    Win (planned T) I Γ ↔ Win T I Γ := by
  constructor
  · intro h
    induction h with
    | goal h => exact .goal h
    | step U hU _ ih =>
      obtain ⟨p, -, ho, rfl⟩ := hU
      exact cov_of_leads p _ ((leads_iff_planned (cov_down hI) (.goal h0) p _).2 ⟨ho, fun l => ih _ ⟨l, rfl⟩⟩)
  · intro h
    induction h with
    | goal h => exact .goal h
    | @step Γ U hU _ ih =>
      obtain ⟨e, -, ho, rfl⟩ := hU
      have one := (leads_iff_planned (cov_down (T := planned T) (A := Set.univ) hI) (.goal h0) (.ask e fun _ => .stop) Γ).1
        ⟨ho, fun o => ih _ ⟨o, rfl⟩⟩
      exact .step _ ⟨_, trivial, one.1, rfl⟩ (by rintro _ ⟨l, rfl⟩; exact one.2 l)

/-- What `n` acts settle, one planned act settles. -/
theorem winIn_one {T : Act X E O} {I : Set (Set X)} (hI : Down I) (h0 : ∅ ∈ I) {n : ℕ} {Γ : Set X}
    (h : WinIn T Set.univ I n Γ) : WinIn (planned T) Set.univ I 1 Γ := by
  obtain ⟨p, -, hp⟩ := Plan.winIn_iff.1 h
  have := (leads_iff_planned hI h0 p Γ).1 hp
  exact winIn_succ.2 (.inr ⟨p, trivial, this⟩)

/-! ## 3. What functions `read`, `eff` cannot say -/

/-- With one reading and one effect in each situation, being sure of `G ∪ H` from one situation is being sure of one. -/
theorem exact_split {read : E → X → O} {eff : E → X → X} {G H : Set X} {x : X}
    (h : Win (exact read eff) {Γ | Γ ⊆ G ∪ H} {x}) :
    Win (exact read eff) {Γ | Γ ⊆ G} {x} ∨ Win (exact read eff) {Γ | Γ ⊆ H} {x} := by
  generalize hΓ : ({x} : Set X) = Γ at h
  induction h generalizing x with
  | goal h => subst hΓ; exact (h rfl).imp (fun h => .goal (by simpa using h)) fun h => .goal (by simpa using h)
  | step U hU _ ih =>
    subst hΓ
    obtain ⟨e, -, -, rfl⟩ := hU
    have hp : ({eff e x} : Set X) = post (exact read eff) e (read e x) {x} := by
      ext y; exact ⟨by rintro rfl; exact ⟨x, rfl, rfl, rfl⟩, by rintro ⟨_, rfl, -, rfl⟩; rfl⟩
    have lift {K : Set X} (h : Win (exact read eff) {Γ | Γ ⊆ K} {eff e x}) : Win (exact read eff) {Γ | Γ ⊆ K} {x} := by
      refine .step _ ⟨e, trivial, exact_open _ _ _ _, rfl⟩ ?_
      rintro _ ⟨o, rfl⟩
      refine cov_down (fun _ _ h k => h.trans k) ?_ h
      rintro _ ⟨_, rfl, -, rfl⟩; rfl
    have := ih _ ⟨_, rfl⟩ hp
    dsimp only at this
    rw [← hp] at this
    exact this.imp lift lift

/-- A toss: from `none` to either face. -/
def toss : Act (Option Bool) Unit Unit := fun _ x _ y => x = none ∧ y ≠ none

/-- **No functions `read` and `eff`, for any acts and readings, settle the same things as a toss.** -/
theorem toss_not_exact : ¬ ∃ (E O : Type) (read : E → Option Bool → O) (eff : E → Option Bool → Option Bool),
    ∀ (I : Set (Set (Option Bool))), Down I → ∀ Γ, Win toss I Γ ↔ Win (exact read eff) I Γ := by
  rintro ⟨E, O, read, eff, h⟩
  have d (K : Set (Option Bool)) : Down {Γ | Γ ⊆ K} := fun _ _ h k => h.trans k
  have h1 : Win toss {Γ | Γ ⊆ ({some true} ∪ {some false} : Set (Option Bool))} {none} := by
    refine .step _ ⟨(), trivial, ?_, rfl⟩ ?_
    · rintro _ rfl; exact ⟨(), some true, rfl, by simp⟩
    · rintro _ ⟨o, rfl⟩; refine .goal ?_
      rintro (_ | _ | _) ⟨_, _, _, h⟩ <;> simp at h ⊢
  have no (b : Bool) : ¬ Win toss {Γ | Γ ⊆ ({some b} : Set (Option Bool))} {none} := by
    refine not_cov_iff.2 ⟨{Γ | none ∈ Γ ∨ some (!b) ∈ Γ}, .inl rfl, fun Γ hΓ => ⟨fun h => ?_, ?_⟩⟩
    · rcases hΓ with k | k <;> simpa using h k
    · rintro _ ⟨e, -, ho, rfl⟩
      refine ⟨_, ⟨(), rfl⟩, .inr ?_⟩
      rcases hΓ with k | k
      · exact ⟨_, k, rfl, by simp⟩
      · obtain ⟨_, _, k, _⟩ := ho _ k; cases k
  rcases exact_split ((h _ (d _) _).1 h1) with k | k
  · exact no true ((h _ (d _) _).2 k)
  · exact no false ((h _ (d _) _).2 k)
end A1

/-! ## 4. The cheapest rival: families closed under subsets, and one lemma about pairs -/
namespace A1.Rival
open Inquiry.Resolution (mentionSome partIssue)
open Cascade.Observation (Resolves)
open Cascade.Inquiry.Schema.Bridge
open Cascade.Choice.Transversal (Sufficient)
open Cascade.Support.Resolution.ObstructionCatalogue (obsPrem pairPrem)
open Cascade.Support (Excludes fam)
open Cascade.Inquiry.RestrictionFutures (Obs ObsComplete Delta)

/-- The one lemma about pairs. -/
theorem pairs {X A : Type} {q : X → A} {S : Set X} (h : S.Nonempty ∨ Nonempty A) :
    S ∈ partIssue q ↔ ∀ x ∈ S, ∀ y ∈ S, q x = q y := by
  refine ⟨fun ⟨a, ha⟩ x hx y hy => (ha x hx).trans (ha y hy).symm, fun hp => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · obtain ⟨a⟩ := h.resolve_left (by simp); exact ⟨a, by simp⟩
  · exact ⟨q y, fun x hx => hp x hx y hy⟩

theorem rel {W O A : Type} {Adm : W → Prop} {P : W → O → Prop} {ans : W → A} : Rel.AllResolve Adm P ans ↔
    ∀ x, Adm x → ∀ y, Adm y → ∀ o, P x o → P y o → ans x = ans y := by
  exact ⟨fun h x hx y hy o a b => h o _ _ ⟨x, hx, rfl, a⟩ ⟨y, hy, rfl, b⟩, by
    rintro h o _ _ ⟨x, hx, rfl, a⟩ ⟨y, hy, rfl, b⟩; exact h x hx y hy o a b⟩

theorem down : type_of% @Cascade.Inquiry.Issues.MentionSome.mentionSome_down :=
  fun _ _ _ h ⟨a, ha⟩ => ⟨a, fun x hx => ha x (h hx)⟩

theorem graph : type_of% @Cascade.Inquiry.Issues.MentionSome.mentionSome_graph := fun _ => rfl

theorem cells : type_of% @Cascade.Inquiry.Issues.MentionSome.resolves_iff_cells_partIssue := by
  intro W A O _ q o Γ; simp only [pairs (.inr ‹_›)]
  exact ⟨fun h c x hx y hy => h x hx.1 y hy.1 (hx.2.trans hy.2.symm), fun h x hx y hy e => h _ x ⟨hx, e⟩ y ⟨hy, rfl⟩⟩

theorem relCells : type_of% @Rel.allResolve_iff_partIssue := by
  intro W O A Adm P ans _; simp only [pairs (.inr ‹_›), rel]
  exact ⟨fun h o x hx y hy => h x hx.1 y hy.1 o hx.2 hy.2, fun h x hx y hy o a b => h o x ⟨hx, a⟩ y ⟨hy, b⟩⟩

theorem exactRel : type_of% @Rel.allResolve_iff_resolves_of_exact := by
  intro W O A Adm P ans obs h h'; rw [rel]
  exact ⟨fun k x hx y hy e => k x hx y hy _ (h x hx) (e ▸ h y hy),
    fun k x hx y hy o a b => k x hx y hy ((h' x hx o a).symm.trans (h' y hy o b))⟩

theorem silence : type_of% @Rel.allResolve_withSilence_iff := by
  intro W O A Adm P ans; simp only [rel, Resolves, Rel.withSilence, Option.forall, Option.elim]; grind

theorem implication : type_of% @Cascade.Inquiry.Issues.PartitionDecomposition.resolves_iff_inqImp := by
  intro W A O _ q o Γ
  rw [cells]
  exact ⟨fun h T hT ⟨c, hc⟩ => down _ (Γ ∩ o ⁻¹' {c}) T (fun x hx => ⟨hT hx, hc x hx⟩) (h c),
    fun h c => h _ Set.inter_subset_left ⟨c, fun x hx => hx.2⟩⟩

theorem confused : type_of% @Cascade.Inquiry.Issues.ResidualPairs.no_confused_iff_cells := by
  intro M A B _ Γ s q
  rw [← cells]; simp only [Cascade.Family.Expansion.Refinement.Confused, Resolves]; grind

theorem constantReading : type_of% @Residual.allResolve_iff_resolves_pair := by
  intro M B C A Γ s q o h; rw [rel]
  exact ⟨fun k x hx y hy e => k x hx y hy _ (Prod.mk.inj e).2 rfl,
    fun k x hx y hy c a b => k x hx y hy (Prod.ext (h x hx y hy rfl) (a.trans b.symm))⟩

theorem pairCells : type_of% @Residual.resolves_pair_iff_allResolve_cells := by
  intro M B C A Γ s q o
  simp only [rel, Resolves, Prod.mk.injEq]
  exact ⟨fun h b x hx y hy c a b => h x hx.1 y hy.1 ⟨hx.2.trans hy.2.symm, a.trans b.symm⟩,
    fun h x hx y hy e => h (s x) x ⟨hx, rfl⟩ y ⟨hy, e.1.symm⟩ _ e.2 rfl⟩

theorem needed : type_of% @Residual.needed_iff_cells := by
  intro M B C A Γ s q o
  rw [Residual.Needed, pairCells, and_comm, ← not_forall]
  exact and_congr_right fun _ => not_congr ⟨fun h b x hx y hy => h x hx.1 y hy.1,
    fun h x hx y hy e => h (s x) x ⟨hx, rfl⟩ y ⟨hy, e.symm⟩ e⟩

theorem rneeded : type_of% @Residual.rneeded_graph_iff := by
  intro M B C A Γ s q o
  refine and_congr_right fun _ => rel.trans ?_
  exact ⟨fun h x hx y hy e => h x hx y hy (s y, o y) (Prod.mk.inj e) ⟨rfl, rfl⟩,
    fun h x hx y hy c a b => h x hx y hy (Prod.ext (a.1.trans b.1.symm) (a.2.trans b.2.symm))⟩

/-- Sets of tests: the pairs lemma on each cell. -/
theorem tests {X ι O A : Type} {q : X → A} {t : ι → X → O} {J : Set ι} {Γ : Set X} :
    Sufficient (partIssue q) t J Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := by
  refine (forall₂_congr fun x hx => pairs (S := {y | y ∈ Γ ∧ ∀ i ∈ J, t i y = t i x}) (.inl ⟨x, hx, fun _ _ => rfl⟩)).trans ⟨fun h x hx y hy hq => ?_, ?_⟩
  · by_contra! hn
    exact hq (h y hy x ⟨hx, hn⟩ y ⟨hy, fun _ _ => rfl⟩)
  · intro h x _ y hy z hz
    by_contra hq
    obtain ⟨i, hi, hne⟩ := h y hy.1 z hz.1 hq
    exact hne ((hy.2 i hi).trans (hz.2 i hi).symm)

theorem sufficientPairs : type_of% @Cascade.Choice.Transversal.sufficient_partIssue_iff := fun _ => tests

theorem cover : type_of% @Cascade.Choice.Transversal.sufficient_isNone_iff_cover := by
  intro U ι S B
  rw [tests]
  constructor
  · intro h u; simpa using h none trivial (some u) trivial (by simp)
  · rintro h (_ | x) - (_ | y) - hq <;> simp_all

theorem maximal : type_of% @Cascade.Choice.Describability.maximal_insufficient_eq_agree := by
  intro X ι O t Γ A q M hM
  have hn := hM.1
  simp only [Set.mem_ofPred_eq, tests] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hq, hag⟩ := hn
  refine ⟨x, hx, y, hy, hq, hM.eq_of_subset (fun h => ?_) hag⟩
  obtain ⟨i, hi, hne⟩ := tests.1 h x hx y hy hq
  exact hne hi

/-- Premises and smallest unsettled parts, for any family closed under subsets. -/
theorem hits {M P : Type} {I : Set (Set M)} (hI : ∀ S T, T ⊆ S → S ∈ I → T ∈ I) {base : Set M}
    (hc : ObsComplete I base) {prem : P → M → Prop} {S : Set P} :
    fam base prem S ∈ I ↔ ∀ O ∈ Obs I base, ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m := by
  constructor
  · intro h O hO; by_contra! hn
    exact hO.2.1 (hI (fam base prem S) O (fun m hm => ⟨hO.1 hm, hn m hm⟩) h)
  · intro h; by_contra hn
    obtain ⟨O, hO, hO'⟩ := hc (fam base prem S) (fun _ hm => hm.1) hn
    obtain ⟨m, hm, p, hp, hpm⟩ := h O ⟨hO.trans fun _ hm => hm.1, hO'⟩
    exact hpm ((hO hm).2 p hp)

theorem resolvesHits : type_of% @Cascade.Support.Resolution.ObstructionCatalogue.resolves_iff_hits :=
  fun R _ _ hc _ => (hits (down R) hc).trans ⟨fun h O h1 h2 => h O ⟨h1, h2⟩, fun h O hO => h O hO.1 hO.2⟩

theorem insertNew : type_of% @Cascade.Inquiry.RestrictionFutures.Limits.AddedSituation.insert_criterion_needs_new := by
  refine ⟨by simp [Cascade.Withdrawal.SameFuture], fun h => ?_⟩
  have := (h {false} (Set.subset_univ _)).1 ⟨false, by simp⟩
  simpa using (pairs (.inr inferInstance)).1 this true (by simp) false (by simp)

theorem lastingPart : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.lasting_partIssue := by
  intro X E eff A f; ext S
  simp only [Cascade.Inquiry.DisturbingTests.AdaptivePlans.lasting, partIssue, Set.mem_ofPred_eq, Set.forall_mem_image,
    funext_iff]
  exact ⟨fun h => ⟨fun w => (h w).choose, fun x hx w => (h w).choose_spec hx⟩, fun ⟨a, h⟩ w => ⟨a w, fun x hx => h x hx w⟩⟩

theorem lastingPairs : type_of% @Cascade.Inquiry.DisturbingTests.AdaptivePlans.mem_lasting_partIssue_iff := by
  intro X E eff A f S hS
  rw [lastingPart, pairs (.inl hS)]
  exact forall₄_congr fun x _ y _ => funext_iff.trans ⟨fun h u _ => h u, fun h u => h u fun _ _ => trivial⟩
/-! ### What lasts: B1's own `exists_list` mentions no act, so only the adapter has to change -/
section
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Model Tree preset lasting)
open Cascade.Withdrawal.Ledgers.EntryLedger (Fut)
variable {X E O A : Type} (M : Model X E O) {F : Set X} {f : X → A}

theorem settles {t : Tree E O} : M.SettlesPresent F (lasting M.effect (partIssue f)) t ↔
    ∀ x ∈ F, ∀ y ∈ F, M.run t x = M.run t y →
      Acts.Alike M.effect f (M.final (M.asks t x) x) (M.final (M.asks t y) y) := by
  rw [lastingPart]
  refine forall₂_congr fun x hx => (pairs (S := M.presentCell F t x) (.inl ⟨_, x, ⟨hx, rfl⟩, rfl⟩)).trans ⟨?_, ?_⟩
  · exact fun h y hy e => congrFun (h _ ⟨x, ⟨hx, rfl⟩, rfl⟩ _ ⟨y, ⟨hy, e.symm⟩, rfl⟩)
  · rintro h _ ⟨a, ⟨ha, ea⟩, rfl⟩ _ ⟨b, ⟨hb, eb⟩, rfl⟩
    exact funext fun u => (h a ha ea.symm u).symm.trans (h b hb eb.symm u)

theorem lastingLength : type_of% @Model.exists_lasting_partIssue_length_le := by
  intro X E O M F A f hF hcl h
  lift F to Finset X using hF
  obtain ⟨w, hw, hd⟩ := Acts.exists_list (read := M.read) (eff := M.effect) (f := f) hcl
    fun x hx y hy => (h x hx y hy).imp fun v => (B1.deals_iff M).1
  refine ⟨w, by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hw, (settles M).2 fun x hx y hy => ?_⟩
  rw [(B1.run_preset M w x).2, (B1.run_preset M w y).2, (B1.run_preset M w x).1, (B1.run_preset M w y).1]
  exact hd x hx y hy

theorem lastingByPairs : type_of% @Model.exists_lasting_partIssue_iff_pairs := by
  intro X E O M F A f hF hcl
  refine ⟨fun ⟨t, ht⟩ x hx y hy => ⟨M.asks t x, (B1.deals_iff M).2 fun hr => ?_⟩,
    fun h => (lastingLength hF hcl h).imp' preset fun _ h => h.2⟩
  rw [(B1.run_eq M t x).2] at hr ⊢
  have e := Acts.Plan.trace_eq_of_readings (B1.toPlan t) hr
  have := (settles M).1 ht x hx y hy (by rw [(B1.run_eq M t x).1, (B1.run_eq M t y).1, e])
  rwa [(B1.run_eq M t x).2, (B1.run_eq M t y).2, e] at this
end
end A1.Rival

#print axioms A1.answers_eq_reply
#print axioms A1.down_iff_relation
#print axioms A1.still_iff
#print axioms A1.shows_iff_share
#print axioms A1.winIn_iff_B5
#print axioms A1.covIn_iff_act
#print axioms A1.course_iff_act
#print axioms A1.next_unsound
#print axioms A1.leads_iff_planned
#print axioms A1.win_planned_iff
#print axioms A1.winIn_one
#print axioms A1.exact_split
#print axioms A1.toss_not_exact
#print axioms A1.Rival.down
#print axioms A1.Rival.graph
#print axioms A1.Rival.cells
#print axioms A1.Rival.relCells
#print axioms A1.Rival.exactRel
#print axioms A1.Rival.silence
#print axioms A1.Rival.implication
#print axioms A1.Rival.confused
#print axioms A1.Rival.constantReading
#print axioms A1.Rival.pairCells
#print axioms A1.Rival.needed
#print axioms A1.Rival.rneeded
#print axioms A1.Rival.sufficientPairs
#print axioms A1.Rival.cover
#print axioms A1.Rival.maximal
#print axioms A1.Rival.resolvesHits
#print axioms A1.Rival.insertNew
#print axioms A1.Rival.lastingPart
#print axioms A1.Rival.lastingPairs
#print axioms A1.Rival.lastingLength
#print axioms A1.Rival.lastingByPairs
