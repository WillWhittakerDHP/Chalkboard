import N1
import N3
import CascadeMemory.Inquiry.Issues.MentionSome
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Settling.Strategies.Settleability
import Cascade.Observation

/-! Inquiry built from acts on standings. `y ≤ c`: `y` is reached from `c` by saying more. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Y1
open Classical _root_.Inquiry.Resolution

/-! ## 0. Standings and acts. Assertions: a family of acts blind to order and repetition -/
section Acts
variable {T E : Type*}

structure Sayings (A : Set (T → T)) : Prop where
  one : id ∈ A
  comp : ∀ a ∈ A, ∀ b ∈ A, a ∘ b ∈ A
  comm : ∀ a ∈ A, ∀ b ∈ A, a ∘ b = b ∘ a
  idem : ∀ a ∈ A, a ∘ a = a

def Reach (A : Set (T → T)) (s t : T) : Prop := ∃ a ∈ A, s = a t

/-- The order of commitment is derived. -/
theorem reach_order {A : Set (T → T)} (h : Sayings A) :
    (∀ s, Reach A s s) ∧ (∀ r s t, Reach A r s → Reach A s t → Reach A r t) ∧
      ∀ s t, Reach A s t → Reach A t s → s = t := by
  refine ⟨fun s => ⟨id, h.one, rfl⟩, ?_, ?_⟩
  · rintro r s t ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a ∘ b, h.comp a ha b hb, rfl⟩
  · rintro s t ⟨a, ha, e⟩ ⟨b, hb, e'⟩
    have i := congrFun (h.idem a ha) t
    have c := congrFun (h.comm a ha b hb) s
    simp only [Function.comp] at i c
    rw [← e] at i
    rw [← e', ← e, i, ← e'] at c
    exact c

/-- A deed is an act on a part of the standing that no assertion touches. -/
def perform (d : T → E) : T × E → T × E := fun s => (s.1, d s.1)
def lift (a : T → T) : T × E → T × E := fun s => (a s.1, s.2)

/-- Indifference to order (N3) is constancy of the deed on all later standings. -/
theorem commutes_iff (A : Set (T → T)) (d : T → E) (s : T) (e : E) :
    (∀ a ∈ A, perform d (lift a (s, e)) = lift a (perform d (s, e))) ↔
      ∀ y, Reach A y s → d y = d s := by
  simp only [perform, lift, Prod.mk.injEq, true_and, Reach]
  exact ⟨by rintro h _ ⟨a, ha, rfl⟩; exact h a ha, fun h a ha => h _ ⟨a, ha, rfl⟩⟩

/-- If everything may be said together, settled deeds never differ: rival answers need some combinations to be ruled out. -/
theorem no_rivals_without_absurdity {A : Set (T → T)} (h : Sayings A) (d : T → E) {s y z : T}
    (hy : Reach A y s) (hz : Reach A z s) (sy : ∀ x, Reach A x y → d x = d y)
    (sz : ∀ x, Reach A x z → d x = d z) : d y = d z := by
  obtain ⟨a, ha, rfl⟩ := hy; obtain ⟨b, hb, rfl⟩ := hz
  have c := congrFun (h.comm a ha b hb) s
  exact (sy _ ⟨b, hb, c⟩).symm.trans (sz _ ⟨a, ha, rfl⟩)

/-- Which acts are assertions is not fixed by the standings: no name-free choice exists here. -/
theorem assertion_not_intrinsic : ¬ ∃ A : Set (Bool → Bool), Sayings A ∧ (∃ a ∈ A, a ≠ id) ∧
    ∀ π : Equiv.Perm Bool, ∀ a ∈ A, π ∘ a ∘ π.symm ∈ A := by
  rintro ⟨A, h, ⟨a, ha, ne⟩, u⟩
  have hb := u Equiv.boolNot a ha
  have i := h.idem a ha
  have c := h.comm a ha _ hb
  revert ne i c; clear ha hb u h; revert a; decide
end Acts

/-! ## 1. Questions on an arbitrary order of standings (absurd standings left out) -/
section Order
variable {P : Type*} [PartialOrder P] {E : Type*}

/-- Nothing said later changes the deed. -/
def Settled (d : P → E) (c : P) : Prop := ∀ y ≤ c, d y = d c

theorem settled_down {d : P → E} {c y : P} (h : Settled d c) (hy : y ≤ c) : Settled d y :=
  fun z hz => (h z (hz.trans hy)).trans (h y hy).symm
theorem settled_min (d : P → E) {c : P} (h : IsMin c) : Settled d c :=
  fun y hy => by rw [le_antisymm hy (h hy)]

/-- Below standings that can always be extended, two kinds can be interleaved. -/
theorem interleave (Q : Set P) (low : ∀ c ∈ Q, ∀ y ≤ c, y ∈ Q) (nm : ∀ c ∈ Q, ∃ y, y < c) :
    ∃ S : Set P, ∀ c ∈ Q, (∃ y ≤ c, y ∈ S) ∧ ∃ y ≤ c, y ∉ S := by
  let G : Set (Set P × Set P) := {p | Disjoint p.1 p.2 ∧
    ∀ c, c ∈ p.1 ∨ c ∈ p.2 → (∃ y ≤ c, y ∈ p.1) ∧ ∃ y ≤ c, y ∈ p.2}
  obtain ⟨m, hm⟩ : ∃ m, Maximal (· ∈ G) m := by
    refine zorn_le₀ G fun C hC ch => ?_
    refine ⟨(⋃ p ∈ C, p.1, ⋃ p ∈ C, p.2), ⟨?_, ?_⟩, fun p hp =>
      ⟨Set.subset_biUnion_of_mem (u := fun p : Set P × Set P => p.1) hp,
       Set.subset_biUnion_of_mem (u := fun p : Set P × Set P => p.2) hp⟩⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Set.mem_iUnion, exists_prop] at hx hx'
      obtain ⟨p, hp, h1⟩ := hx; obtain ⟨r, hr, h2⟩ := hx'
      rcases ch.total hp hr with h | h
      · exact Set.disjoint_left.1 (hC hr).1 (h.1 h1) h2
      · exact Set.disjoint_left.1 (hC hp).1 h1 (h.2 h2)
    · intro c hc
      simp only [Set.mem_iUnion, exists_prop] at hc ⊢
      obtain ⟨p, hp, h⟩ : ∃ p ∈ C, c ∈ p.1 ∨ c ∈ p.2 := by
        rcases hc with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
        exacts [⟨p, hp, .inl h⟩, ⟨p, hp, .inr h⟩]
      obtain ⟨⟨y, hy, h1⟩, z, hz, h2⟩ := (hC hp).2 c h
      exact ⟨⟨y, hy, p, hp, h1⟩, z, hz, p, hp, h2⟩
  refine ⟨m.1, fun c hc => ?_⟩
  by_cases h : ∃ y ≤ c, y ∈ m.1 ∨ y ∈ m.2
  · obtain ⟨y, hy, h⟩ := h
    obtain ⟨⟨u, hu, h1⟩, v, hv, h2⟩ := hm.1.2 y h
    exact ⟨⟨u, hu.trans hy, h1⟩, v, hv.trans hy, fun k => Set.disjoint_left.1 hm.1.1 k h2⟩
  exfalso
  have h' : ∀ y ≤ c, y ∉ m.1 ∧ y ∉ m.2 := fun y hy =>
    ⟨fun k => h ⟨y, hy, .inl k⟩, fun k => h ⟨y, hy, .inr k⟩⟩
  choose! g hg using nm
  let u : ℕ → P := fun n => g^[n] c
  have us : ∀ n, u (n + 1) = g (u n) := fun n => Function.iterate_succ_apply' g n c
  have uQ : ∀ n, u n ∈ Q ∧ u n ≤ c := by
    intro n; induction n with
    | zero => exact ⟨hc, le_rfl⟩
    | succ n ih =>
      have := hg _ ih.1
      rw [us]; exact ⟨low _ ih.1 _ this.le, this.le.trans ih.2⟩
  have ua : StrictAnti u := strictAnti_nat_of_succ_lt fun n => by rw [us]; exact hg _ (uQ n).1
  have bad : ((m.1 ∪ {x | ∃ n, x = u (2 * n)}, m.2 ∪ {x | ∃ n, x = u (2 * n + 1)}) : Set P × Set P) ∈ G := by
    constructor
    · rw [Set.disjoint_left]
      rintro x (h1 | ⟨n, rfl⟩) (h2 | ⟨k, e⟩)
      · exact Set.disjoint_left.1 hm.1.1 h1 h2
      · exact (h' x (e ▸ (uQ _).2)).1 h1
      · exact (h' _ (uQ _).2).2 h2
      · have := ua.injective e; omega
    · have key : ∀ n, (∃ y ≤ u n, ∃ k, y = u (2 * k)) ∧ ∃ y ≤ u n, ∃ k, y = u (2 * k + 1) :=
        fun n => ⟨⟨_, ua.antitone (by omega : n ≤ 2 * n), n, rfl⟩, _, ua.antitone (by omega : n ≤ 2 * n + 1), n, rfl⟩
      have fin : ∀ n, (∃ y ≤ u n, y ∈ m.1 ∪ {x | ∃ n, x = u (2 * n)}) ∧
          ∃ y ≤ u n, y ∈ m.2 ∪ {x | ∃ n, x = u (2 * n + 1)} := fun n =>
        ⟨(key n).1.imp fun y h => ⟨h.1, .inr h.2⟩, (key n).2.imp fun y h => ⟨h.1, .inr h.2⟩⟩
      have old : ∀ x, x ∈ m.1 ∨ x ∈ m.2 → (∃ y ≤ x, y ∈ m.1 ∪ {x | ∃ n, x = u (2 * n)}) ∧
          ∃ y ≤ x, y ∈ m.2 ∪ {x | ∃ n, x = u (2 * n + 1)} := fun x hx =>
        ⟨(hm.1.2 x hx).1.imp fun y h => ⟨h.1, .inl h.2⟩, (hm.1.2 x hx).2.imp fun y h => ⟨h.1, .inl h.2⟩⟩
      rintro x ((h1 | ⟨n, rfl⟩) | (h1 | ⟨n, rfl⟩))
      exacts [old x (.inl h1), fin _, old x (.inr h1), fin _]
  have := (hm.2 bad ⟨Set.subset_union_left, Set.subset_union_left⟩).1 (Or.inr ⟨0, rfl⟩)
  exact (h' c le_rfl).1 this

/-- MAIN 1. What deeds can leave open, on any order: no situations, meets or finiteness. Two deeds suffice. -/
theorem question_range (D : Set P) :
    (∃ d : P → Bool, ∀ c, c ∈ D ↔ Settled d c) ↔ IsLowerSet D ∧ ∀ c, IsMin c → c ∈ D := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨fun a b hba ha => (h b).2 (settled_down ((h a).1 ha) hba), fun c hc => (h c).2 (settled_min d hc)⟩
  · rintro ⟨low, mn⟩
    obtain ⟨S, hS⟩ := interleave {c | ∀ y ≤ c, y ∉ D} (fun c hc y hy z hz => hc z (hz.trans hy))
      (fun c hc => by
        by_contra h; push Not at h
        exact hc c le_rfl (mn c fun y hy => (hy.lt_or_eq.resolve_left (h y)).ge))
    refine ⟨fun c => decide (c ∈ D ∨ ((∀ y ≤ c, y ∉ D) ∧ c ∈ S)), fun c => ⟨fun hc y hy => ?_, fun h => ?_⟩⟩
    · simp [hc, low hy hc]
    · by_contra hc
      by_cases k : ∀ y ≤ c, y ∉ D
      · obtain ⟨⟨y, hy, h1⟩, z, hz, h2⟩ := hS c k
        have e := (h y hy).trans (h z hz).symm
        have ky : ∀ x ≤ y, x ∉ D := fun x hx => k x (hx.trans hy)
        have : y ∈ D ∨ ((∀ x ≤ y, x ∉ D) ∧ y ∈ S) := .inr ⟨ky, h1⟩
        simp only [decide_eq_decide] at e
        rcases e.1 this with h3 | h3
        exacts [k z hz h3, h2 h3.2]
      · have k' := k
        push Not at k
        obtain ⟨y, hy, h1⟩ := k
        have e := h y hy
        simp only [decide_eq_decide] at e
        rcases e.1 (.inl h1) with h3 | h3
        exacts [hc h3, k' h3.1]

/-- One question is settled only at complete standings. -/
theorem hardest : ∃ d : P → Bool, ∀ c, Settled d c ↔ IsMin c := by
  obtain ⟨d, h⟩ := (question_range {c : P | IsMin c}).2
    ⟨fun a b hba ha => ha.mono hba, fun _ h => h⟩
  exact ⟨d, fun c => (h c).symm⟩

/-- What is lost without complete standings: a question nothing ever settles. -/
theorem without_situations (h : ∀ c : P, ∃ y, y < c) : ∃ d : P → Bool, ∀ c, ¬ Settled d c := by
  obtain ⟨d, hd⟩ := hardest (P := P)
  exact ⟨d, fun c k => let ⟨_, hy⟩ := h c; hy.not_ge ((hd c).1 k hy.le)⟩

/-- MAIN 2. Situations derived: complete standings exist below every standing iff every question can be settled from every standing. -/
theorem situations_iff :
    (∀ d : P → Bool, ∀ c, ∃ y ≤ c, Settled d y) ↔ ∀ c : P, ∃ w ≤ c, IsMin w := by
  constructor
  · intro h c
    obtain ⟨d, hd⟩ := hardest (P := P)
    exact (h d c).imp fun y hy => ⟨hy.1, (hd y).1 hy.2⟩
  · exact fun h d c => (h c).imp fun y hy => ⟨hy.1, settled_min d hy.2⟩

/-- An ideal situation (any body of standings, e.g. a maximal filter) settles all questions only if it contains a complete standing. -/
theorem ideal_situation_iff (w : Set P) :
    (∀ d : P → Bool, ∃ c ∈ w, Settled d c) ↔ ∃ c ∈ w, IsMin c := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := hardest (P := P)
    exact (h d).imp fun y hy => ⟨hy.1, (hd y).1 hy.2⟩
  · exact fun h d => h.imp fun y hy => ⟨hy.1, settled_min d hy.2⟩

/-- Task 5: something is open at `c` iff something more could be said; nothing earlier is needed. -/
theorem open_iff_extendable (c : P) : (∃ d : P → Bool, ¬ Settled d c) ↔ ∃ y, y < c := by
  constructor
  · rintro ⟨d, h⟩
    by_contra k; push Not at k
    exact h (settled_min d fun y hy => (hy.lt_or_eq.resolve_left (k y)).ge)
  · rintro ⟨y, hy⟩
    obtain ⟨d, hd⟩ := hardest (P := P)
    exact ⟨d, fun h => hy.not_ge ((hd c).1 h hy.le)⟩

/-! ## 2. Contents: assertion, denial, supposition; a question is an undeniable content -/

theorem mem_himp (p a : LowerSet P) (c : P) : c ∈ p ⇨ a ↔ ∀ y ≤ c, y ∈ p → y ∈ a := by
  rw [← LowerSet.Iic_le, le_himp_iff]
  exact ⟨fun h y hy hp => h ⟨hy, hp⟩, fun h y hy => h y hy.1 hy.2⟩
theorem mem_compl (p : LowerSet P) (c : P) : c ∈ pᶜ ↔ ∀ y ≤ c, y ∉ p := by
  rw [← himp_bot, mem_himp]; rfl

/-- Contents that some deed asks. -/
def IsQuestion (D : LowerSet P) : Prop := ∃ d : P → Bool, ∀ c, c ∈ D ↔ Settled d c

/-- What cannot be denied is a question. -/
theorem question_of_undeniable {D : LowerSet P} (h : Dᶜ = ⊥) : IsQuestion D := by
  refine (question_range (D : Set P)).2 ⟨D.lower, fun c hc => ?_⟩
  by_contra k
  have : c ∈ Dᶜ := (mem_compl D c).2 fun y hy hD => k (by rwa [le_antisymm hy (hc hy)] at hD)
  rw [h] at this; exact this

/-- MAIN 3. Questions are exactly the undeniable contents, iff situations exist. -/
theorem question_iff_undeniable :
    (∀ D : LowerSet P, IsQuestion D ↔ Dᶜ = ⊥) ↔ ∀ c : P, ∃ w ≤ c, IsMin w := by
  rw [← situations_iff]
  constructor
  · intro h d c
    have := (h ⟨{c | Settled d c}, fun a b hba ha => settled_down ha hba⟩).1 ⟨d, fun _ => Iff.rfl⟩
    by_contra k; push Not at k
    have m : c ∈ (⊥ : LowerSet P) := this ▸ (mem_compl _ c).2 k
    exact m
  · refine fun h D => ⟨?_, question_of_undeniable⟩
    rintro ⟨d, hd⟩
    refine le_bot_iff.1 fun c hc => ?_
    obtain ⟨y, hy, hs⟩ := h d c
    exact ((mem_compl D c).1 hc y hy ((hd y).2 hs)).elim

/-- Every content is an assertion together with a question. -/
theorem content_splits (p : LowerSet P) : p = pᶜᶜ ⊓ (p ⊔ pᶜ) ∧ IsQuestion (p ⊔ pᶜ) := by
  refine ⟨?_, question_of_undeniable (by simp [compl_sup])⟩
  rw [inf_sup_left, inf_comm pᶜᶜ pᶜ, inf_compl_self, sup_bot_eq, inf_eq_right.2 le_compl_compl]

/-! ## 3. Responses: what they address, and rivals -/

/-- Deeds still possible: the alternatives are computed. -/
def Live (d : P → E) (c : P) : Set E := {e | ∃ y ≤ c, d y = e}
def Addresses (d : P → E) (c y : P) : Prop := Live d y ≠ Live d c

theorem settled_iff_live (d : P → E) (c : P) : Settled d c ↔ (Live d c).Subsingleton := by
  constructor
  · rintro h _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩; exact (h y hy).trans (h z hz).symm
  · exact fun h y hy => h ⟨y, hy, rfl⟩ ⟨c, le_rfl, rfl⟩

/-- Whatever settles an open question addresses it, a negative answer included. -/
theorem settling_addresses {d : P → E} {c y : P} (ho : ¬ Settled d c) (hs : Settled d y) :
    Addresses d c y := fun e => ho ((settled_iff_live d c).2 (e ▸ (settled_iff_live d y).1 hs))

/-- Settled standings with different deeds exclude each other. -/
theorem different_deeds_exclude {d : P → E} {y z : P} (hy : Settled d y) (hz : Settled d z)
    (h : d y ≠ d z) : ¬ ∃ x, x ≤ y ∧ x ≤ z := fun ⟨x, h1, h2⟩ => h ((hy x h1).symm.trans (hz x h2))

/-- Rival answers need only that unheld standings can be excluded; no Boolean negation. -/
theorem rival_of_separative (sep : ∀ a b : P, ¬ a ≤ b → ∃ z ≤ a, ¬ ∃ x, x ≤ z ∧ x ≤ b)
    (sit : ∀ c : P, ∃ w ≤ c, IsMin w) {d : P → E} {c m : P} (ho : ¬ Settled d c) (hm : Settled d m) :
    ∃ m' ≤ c, Settled d m' ∧ ¬ ∃ x, x ≤ m' ∧ x ≤ m := by
  obtain ⟨z, hz, h⟩ := sep c m fun k => ho (settled_down hm k)
  obtain ⟨w, hw, hmin⟩ := sit z
  exact ⟨w, hw.trans hz, settled_min d hmin, fun ⟨x, h1, h2⟩ => h ⟨x, h1.trans hw, h2⟩⟩

/-! ## 4. Presupposition: failure is reached by saying more, lapse only by taking back -/

def Failed (d : P → Option E) (c : P) : Prop := ∀ y ≤ c, d y = none
/-- Held presupposition: nothing further makes the question fail. -/
def Secured (d : P → Option E) (c : P) : Prop := ∀ y ≤ c, ¬ Failed d y

def failing (d : P → Option E) : LowerSet P := ⟨{c | Failed d c}, fun _ _ h k y hy => k y (hy.trans h)⟩
/-- Securing is commitment to the denial of failure: the presupposition is a content. -/
theorem secured_iff (d : P → Option E) (c : P) : Secured d c ↔ c ∈ (failing d)ᶜ := by
  rw [mem_compl]; exact Iff.rfl

/-- MAIN 4. Saying more never undoes a presupposition held, nor turns it into failure. -/
theorem no_lapse_by_growth {d : P → Option E} {c y : P} (hy : y ≤ c) (h : Secured d c) :
    Secured d y ∧ ¬ Failed d y := ⟨fun z hz => h z (hz.trans hy), h y hy⟩
theorem no_revival_by_growth {d : P → Option E} {c y : P} (hy : y ≤ c) (h : Failed d c) :
    Failed d y := fun z hz => h z (hz.trans hy)
end Order

/-- Three situations; the third fails the presupposition. -/
def three : {s : Finset (Fin 3) // s.Nonempty} → Option Bool :=
  fun s => if s.1 = {0} then some true else if s.1 = {1} then some false else none
/-- Lapse without failure: from {0,1}, taking back gives a standing neither secured nor failed; from there {2} fails. -/
theorem lapse_is_not_failure :
    Secured three ⟨{0, 1}, by decide⟩ ∧ ¬ Secured three ⟨{0, 1, 2}, by decide⟩ ∧
      ¬ Failed three ⟨{0, 1, 2}, by decide⟩ ∧ Failed three ⟨{2}, by decide⟩ := by
  unfold Secured Failed three; decide

/-! ### N1's places as an order of standings -/
section Places
variable {X : Type*}
def St (X : Type*) := X → Option X
instance : PartialOrder (St X) where
  le f g := N1.Grows (X := X) g f
  le_refl _ _ _ h := h
  le_trans _ _ _ h k a b e := h a b (k a b e)
  le_antisymm f g h k := funext fun a => by
    cases e : f a with
    | some b => exact (k a b e).symm
    | none => cases e' : g a with
      | none => rfl
      | some b => exact absurd (h a b e') (by simp [e])

noncomputable def put (f : St X) (q : X) (v : Option X) : St X := fun a => if a = q then v else f a

/-- the deed "take what stands where `q` points" -/
def chase (q : X) (f : St X) : Option X := (f q).bind f

theorem chase_at {q p : X} {f : St X} (h : f q = some p) : chase q f = f p := by unfold chase; rw [h]; rfl
theorem put_self (f : St X) (q : X) (v : Option X) : put f q v q = v := by simp [put]
theorem put_ne (f : St X) {q a : X} (v : Option X) (h : a ≠ q) : put f q v a = f a := by simp [put, h]

theorem chase_can (q : X) (f : St X) : ∃ g ≤ f, chase q g ≠ none := by
  cases e : f q with
  | none =>
    refine ⟨put f q (some q), fun a b h => ?_, by
      rw [chase_at (put_self f q _), put_self]; simp⟩
    have : a ≠ q := by rintro rfl; simp [e] at h
    simpa [put, this] using h
  | some p =>
    cases e' : f p with
    | some o => exact ⟨f, le_rfl, by rw [chase_at e, e']; simp⟩
    | none =>
      have hpq : q ≠ p := by rintro rfl; simp [e] at e'
      refine ⟨put f p (some p), fun a b h => ?_, by
        rw [chase_at ((put_ne f _ hpq).trans e), put_self]; simp⟩
      have : a ≠ p := by rintro rfl; simp [e'] at h
      simpa [put, this] using h

/-- N1 recovered: this question is settled iff the place is filled, and never fails. -/
theorem places_settled_iff (q : X) (f : St X) :
    (Settled (chase q) f ↔ chase q f ≠ none) ∧ ¬ Failed (chase q) f := by
  obtain ⟨g, hg, h⟩ := chase_can q f
  refine ⟨⟨fun s e => h ((s g hg).trans e), fun h y hy => ?_⟩, fun k => h (k g hg)⟩
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨p, hp, hpo⟩ := Option.bind_eq_some_iff.1 ho
  rw [ho]; exact Option.bind_eq_some_iff.2 ⟨p, hy q p hp, hy p o hpo⟩

/-- N1's lapse: while `q` points to `p` only filling `p` settles; with the pointer withdrawn `p` drops out. -/
theorem places_lapse {q p : X} {f : St X} (hq : f q = some p) (hp : f p = none) :
    (∀ g ≤ f, (chase q g ≠ none ↔ g p ≠ none)) ∧ ¬ put f q none ≤ f ∧
      ∃ g ≤ put f q none, chase q g ≠ none ∧ g p = none := by
  have hpq : p ≠ q := by rintro rfl; simp [hq] at hp
  refine ⟨fun g hg => ?_, fun h => ?_, put f q (some q), ?_, ?_, ?_⟩
  · unfold chase; rw [hg q p hq]; rfl
  · have := h q p hq; simp [put] at this
  · intro a b h
    by_cases e : a = q
    · subst e; simp [put] at h
    · simpa [put, e] using h
  · rw [chase_at (put_self f q _), put_self]; simp
  · simpa [put, hpq] using hp
end Places

/-! ## 5. Commitment contents only finitely combined: what derived situations cannot do -/
/-- Prime ideals as situations: all of them meet `D` iff finitely many members of `D` exhaust the cases. -/
theorem finitely_answered {B : Type*} [DistribLattice B] [BoundedOrder B] (D : Set B) :
    (∀ J : Order.Ideal B, J.IsPrime → ∃ d ∈ D, d ∉ J) ↔ ∃ F : Finset B, ↑F ⊆ D ∧ F.sup id = ⊤ := by
  constructor
  · intro h
    by_contra k; push Not at k
    let I : Order.Ideal B :=
      { carrier := {b | ∃ F : Finset B, ↑F ⊆ D ∧ b ≤ F.sup id}
        lower' := fun a b hba ⟨F, hF, ha⟩ => ⟨F, hF, hba.trans ha⟩
        nonempty' := ⟨⊥, ∅, by simp, bot_le⟩
        directed' := by
          rintro a ⟨F, hF, ha⟩ b ⟨G, hG, hb⟩
          refine ⟨a ⊔ b, ⟨F ∪ G, by simp [hF, hG], ?_⟩, le_sup_left, le_sup_right⟩
          rw [Finset.sup_union]; exact sup_le_sup ha hb }
    have top : (⊤ : B) ∉ I := fun ⟨F, hF, e⟩ => k F hF (top_le_iff.1 e)
    have dis' : Disjoint ((Order.PFilter.principal (⊤ : B)) : Set B) (I : Set B) := by
      rw [Set.disjoint_left]; intro x hx hxI
      have : ⊤ ≤ x := Order.PFilter.mem_principal.1 hx
      exact top (top_le_iff.1 this ▸ hxI)
    obtain ⟨J, hJ, hIJ, _⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal dis'
    obtain ⟨d, hd, hdJ⟩ := h J hJ
    exact hdJ (hIJ ⟨{d}, by simpa using hd, by simp⟩)
  · rintro ⟨F, hF, e⟩ J hJ
    by_contra k; push Not at k
    have : F.sup id ∈ J := Finset.sup_induction (p := (· ∈ J)) (Order.Ideal.bot_mem J)
      (fun a ha b hb => Order.Ideal.sup_mem ha hb) fun d hd => k d (hF hd)
    exact hJ.toIsProper.top_notMem (e ▸ this)

/-! ## 6. N3's acts: the range without finiteness or guards -/
theorem quiet_range {L : Type*} [SemilatticeInf L] [BoundedOrder L] (D : Set L) :
    (∃ f : L → L, (∀ c, f c ≤ c) ∧ ∀ c, c ∈ D ↔ N3.Quiet f c) ↔
      IsLowerSet D ∧ ⊥ ∈ D ∧ ∀ t, IsAtom t → t ∈ D := by
  constructor
  · rintro ⟨f, el, h⟩
    refine ⟨fun a b hba ha => (h b).2 (N3.quiet_down ((h a).1 ha) hba), (h _).2 ?_, fun t ht => (h t).2 ?_⟩
    · intro y hy; rw [le_bot_iff.1 hy, inf_bot_eq]; exact le_bot_iff.1 (el ⊥)
    · intro y hy
      rcases ht.le_iff.1 hy with rfl | rfl
      · rw [inf_bot_eq]; exact le_bot_iff.1 (el ⊥)
      · exact (inf_eq_left.2 (el y)).symm
  · rintro ⟨low, bot, atm⟩
    obtain ⟨d, hd⟩ := (question_range {c : {c : L // c ≠ ⊥} | c.1 ∈ D}).2
      ⟨fun a b hba ha => low hba ha, fun c hc => atm c.1 ⟨c.2, fun b hb => by
        by_contra k; exact hb.not_ge (hc (b := ⟨b, k⟩) hb.le)⟩⟩
    let f : L → L := fun c => if h : c ≠ ⊥ then (if d ⟨c, h⟩ then ⊥ else c) else ⊥
    have fb : f ⊥ = ⊥ := by simp [f]
    have fn : ∀ c (h : c ≠ ⊥), f c = if d ⟨c, h⟩ then ⊥ else c := fun c h => by simp [f, h]
    refine ⟨f, fun c => ?_, fun c => ?_⟩
    · by_cases h : c = ⊥
      · rw [h, fb]
      · rw [fn c h]; split
        exacts [bot_le, le_rfl]
    · by_cases h : c = ⊥
      · subst h
        exact ⟨fun _ y hy => by rw [le_bot_iff.1 hy, fb, inf_bot_eq], fun _ => bot⟩
      refine (hd ⟨c, h⟩).trans ⟨fun s y hy => ?_, fun q y hy => ?_⟩
      · by_cases k : y = ⊥
        · rw [k, fb, inf_bot_eq]
        · rw [fn y k, fn c h, s ⟨y, k⟩ hy]; split
          exacts [bot_inf_eq _ |>.symm, (inf_eq_right.2 hy).symm]
      · have := q y.1 hy
        rw [fn y.1 y.2, fn c h] at this
        have hy' : c ⊓ y.1 = y.1 := inf_eq_right.2 hy
        cases e : d ⟨c, h⟩ <;> cases e' : d y
        · rfl
        · exact absurd (by simpa [e, e', hy'] using this.symm) y.2
        · exact absurd (by simpa [e, e'] using this) y.2
        · rfl

end Y1
#print axioms Y1.reach_order
#print axioms Y1.commutes_iff
#print axioms Y1.no_rivals_without_absurdity
#print axioms Y1.assertion_not_intrinsic
#print axioms Y1.settled_down
#print axioms Y1.settled_min
#print axioms Y1.interleave
#print axioms Y1.question_range
#print axioms Y1.hardest
#print axioms Y1.without_situations
#print axioms Y1.situations_iff
#print axioms Y1.ideal_situation_iff
#print axioms Y1.open_iff_extendable
#print axioms Y1.mem_himp
#print axioms Y1.mem_compl
#print axioms Y1.question_of_undeniable
#print axioms Y1.question_iff_undeniable
#print axioms Y1.content_splits
#print axioms Y1.settled_iff_live
#print axioms Y1.settling_addresses
#print axioms Y1.different_deeds_exclude
#print axioms Y1.rival_of_separative
#print axioms Y1.secured_iff
#print axioms Y1.no_lapse_by_growth
#print axioms Y1.no_revival_by_growth
#print axioms Y1.lapse_is_not_failure
#print axioms Y1.chase_at
#print axioms Y1.put_self
#print axioms Y1.put_ne
#print axioms Y1.chase_can
#print axioms Y1.places_settled_iff
#print axioms Y1.places_lapse
#print axioms Y1.finitely_answered
#print axioms Y1.quiet_range
