import Lists

/-!
# One short list settles for good every question that can be settled for good

Definitions `after`, `readings`, `lists`, `post`, `Win`, `answers`, `reply`, `Down` are those of `Acts` and `Lists`.
-/

set_option autoImplicit false

namespace Successor
open Acts

variable {X E O Y : Type*}

/-- One answer now, and one after any further acts (which are known; their readings are not used). -/
def ForGood (eff : E → X → X) (I : Set (Set X)) : Set (Set X) := {Γ | ∀ u, after eff u '' Γ ∈ I}

/-- The list `w`, done from any state of `F`, leaves for each run of readings a state of information in `J`. -/
def ListSettles (read : E → X → O) (eff : E → X → X) (F : Set X) (J : Set (Set X)) (w : List E) : Prop :=
  ∀ o, post (lists read eff) w o F ∈ J

/-- The definition in words: for each start `x` and further acts `u` some answer is acceptable in every state that
is then possible. -/
theorem listSettles_iff [Nonempty Y] {read : E → X → O} {eff : E → X → X} {F : Set X} {R : X → Y → Prop} {w : List E} :
    ListSettles read eff F (ForGood eff (answers (reply R))) w ↔
      ∀ x ∈ F, ∀ u, ∃ y, ∀ x' ∈ F, readings read eff w x' = readings read eff w x → R (after eff (w ++ u) x') y := by
  simp only [ListSettles, ForGood, Set.mem_ofPred_eq, mem_answers_reply, Set.forall_mem_image]
  constructor
  · intro h x hx u
    obtain ⟨y, hy⟩ := h (readings read eff w x) u
    exact ⟨y, fun x' hx' hr => by rw [after_append]; exact hy ⟨x', hx', hr, rfl⟩⟩
  · intro h o u
    by_cases hx : ∃ x ∈ F, readings read eff w x = o
    · obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy⟩ := h x hx u
      refine ⟨y, ?_⟩
      rintro _ ⟨x', hx', hr, rfl⟩
      have := hy x' hx' hr
      rwa [after_append] at this
    · refine ⟨Classical.arbitrary Y, ?_⟩
      rintro _ ⟨x', hx', hr, rfl⟩
      exact (hx ⟨x', hx', hr⟩).elim

section
variable {read : E → X → O} {eff : E → X → X} {I : Set (Set X)}

theorem image_append (v w : List E) (Γ : Set X) : after eff (v ++ w) '' Γ = after eff w '' (after eff v '' Γ) := by
  rw [Set.image_image]; exact Set.image_congr fun x _ => after_append v w x

theorem forGood_down (hI : Down I) : Down (ForGood eff I) := fun _ _ h hΓ u => hI (Set.image_mono h) (hΓ u)

theorem forGood_after {Γ : Set X} (h : Γ ∈ ForGood eff I) (v : List E) : after eff v '' Γ ∈ ForGood eff I := fun u => by
  rw [← image_append]; exact h _

/-- No list tells the two apart. -/
def Twins (read : E → X → O) (eff : E → X → X) (x y : X) : Prop := ∀ u, readings read eff u x = readings read eff u y

theorem Twins.after {x y : X} (h : Twins read eff x y) (v : List E) : Twins read eff (after eff v x) (after eff v y) :=
  fun u => (readings_append_inj (h (v ++ u))).2

/-- No list tells the two apart or brings them together. -/
def Stuck (read : E → X → O) (eff : E → X → X) (x y : X) : Prop :=
  ∀ u, readings read eff u x = readings read eff u y ∧ after eff u x ≠ after eff u y

theorem Stuck.after {x y : X} (h : Stuck read eff x y) (v : List E) : Stuck read eff (after eff v x) (after eff v y) :=
  fun u => ⟨(readings_append_inj (h (v ++ u)).1).2, by rw [← after_append, ← after_append]; exact (h _).2⟩

/-- A state that can be returned to whatever is done. -/
def Returns (eff : E → X → X) (p : X) : Prop := ∀ u, ∃ t, after eff t (after eff u p) = p

/-- On states never told apart, a strategy is a list. -/
theorem list_of_win_twins (hI : Down I) {J : Set (Set X)} (hJ : J = ForGood eff I) {Γ : Set X} (h : Win (exact read eff) J Γ) :
    ∀ P ⊆ Γ, P.Nonempty → (∀ x ∈ P, ∀ y ∈ P, Twins read eff x y) → ∃ v, after eff v '' P ∈ J := by
  subst hJ
  induction h with
  | goal h => exact fun P hP _ _ => ⟨[], forGood_after (forGood_down hI hP h) _⟩
  | step U hU _ ih =>
    rintro P hP ⟨p, hp⟩ ht
    obtain ⟨e, -, ho, rfl⟩ := hU
    obtain ⟨v, hv⟩ := ih _ ⟨read e p, rfl⟩ (eff e '' P) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hP hy, by simpa [readings] using ht y hy p hp [e], rfl⟩) ⟨_, p, hp, rfl⟩ (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (ht x hx y hy).after [e])
    have := image_append (eff := eff) [e] v P
    exact ⟨[e] ++ v, by rw [this]; exact hv⟩

/-! ### Moving every state to one that can be returned to -/

theorem exists_returns {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) {x : X} (hx : x ∈ F) :
    ∃ v, Returns eff (after eff v x) := by
  classical
  let r : X → Set X := fun x => {y | ∃ u, after eff u x = y}
  have hr (x : X) (hx : x ∈ F) : (r x).Finite := F.finite_toSet.subset (by
    rintro _ ⟨u, rfl⟩; exact after_mem (F := (F : Set X)) (fun e x hx => hF e x hx) u hx)
  obtain ⟨v, hv⟩ : ∃ v, ∀ u, (r (after eff v x)).ncard ≤ (r (after eff u x)).ncard := by
    let S := Set.range fun v => (r (after eff v x)).ncard
    obtain ⟨v, hv⟩ := Nat.sInf_mem (s := S) ⟨_, [], rfl⟩
    exact ⟨v, fun u => hv.le.trans (Nat.sInf_le ⟨u, rfl⟩)⟩
  refine ⟨v, fun u => ?_⟩
  have hm := after_mem (F := (F : Set X)) (eff := eff) (fun e x hx => hF e x hx) v hx
  have hsub : r (after eff u (after eff v x)) ⊆ r (after eff v x) := by
    rintro _ ⟨t, rfl⟩; exact ⟨u ++ t, after_append _ _ _⟩
  have := Set.eq_of_subset_of_ncard_le hsub (by have := hv (v ++ u); rwa [after_append] at this) (hr _ hm)
  have h0 : after eff v x ∈ r (after eff v x) := ⟨[], rfl⟩
  rw [← this] at h0
  exact h0

theorem Returns.after {p : X} (h : Returns eff p) (v : List E) : Returns eff (after eff v p) := fun u => by
  obtain ⟨t, ht⟩ := h (v ++ u)
  exact ⟨t ++ v, by rw [← after_append v u, after_append t v, ht]⟩

theorem all_return {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) :
    ∃ w : List E, w.length ≤ F.card * (F.card - 1) ∧ ∀ x ∈ F, Returns eff (after eff w x) := by
  have key : ∀ L : List X, (∀ x ∈ L, x ∈ F) → ∃ w : List E, w.length ≤ L.length * (F.card - 1) ∧
      ∀ x ∈ L, Returns eff (after eff w x) := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], by simp, by simp⟩
    | cons x L ih =>
      intro hL
      obtain ⟨w, hw, h⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
      have hx := after_mem (F := (F : Set X)) (eff := eff) (fun e x hx => hF e x hx) w (hL x (by simp))
      obtain ⟨v, hv, hr⟩ := exists_short (G := {p | Returns eff p}) hF hx (exists_returns hF hx)
      refine ⟨w ++ v, ?_, List.forall_mem_cons.2 ⟨by rw [after_append]; exact hr, fun y hy => ?_⟩⟩
      · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
      · rw [after_append]; exact (h y hy).after v
  obtain ⟨w, hw, h⟩ := key F.toList fun x hx => Finset.mem_toList.1 hx
  exact ⟨w, by simpa using hw, fun x hx => h x (Finset.mem_toList.2 hx)⟩

/-! ### Telling apart or bringing together every pair that can be -/

/-- The two are told apart by `w`, or are together after it, or neither can ever happen. -/
def Dealt (read : E → X → O) (eff : E → X → X) (w : List E) (x y : X) : Prop :=
  readings read eff w x = readings read eff w y →
    after eff w x = after eff w y ∨ Stuck read eff (after eff w x) (after eff w y)

theorem short_pair {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) {x y : X} (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y)
    (h : ¬ Stuck read eff x y) : ∃ v : List E, v.length ≤ F.card.choose 2 ∧
      (readings read eff v x ≠ readings read eff v y ∨ after eff v x = after eff v y) := by
  classical
  let act : E → Finset X → Finset X := fun e s =>
    if (∀ a ∈ s, ∀ b ∈ s, read e a = read e b) ∧ (s.image (eff e)).card = 2 then s.image (eff e) else ∅
  have h0 (w : List E) : after act w ∅ = ∅ := by
    induction w with
    | nil => rfl
    | cons e w ih => simpa [act] using ih
  have key (w : List E) : ∀ x y, x ≠ y → (after act w {x, y} = ∅ ↔
      (readings read eff w x ≠ readings read eff w y ∨ after eff w x = after eff w y)) := by
    induction w with
    | nil => intro x y h; simp [readings, h]
    | cons e w ih =>
      intro x y hne
      rw [after_cons, after_cons, after_cons]
      by_cases hr : read e x = read e y
      · by_cases he : eff e x = eff e y
        · have : act e {x, y} = ∅ := by simp [act, he]
          rw [this, h0, he]; simp
        · have : act e {x, y} = {eff e x, eff e y} := by
            simp only [act]
            rw [ite_eq_left]
            · simp
            · refine ⟨by simp [hr], by simp [Finset.card_pair he]⟩
          rw [this, ih _ _ he]; simp [readings, hr]
      · have : act e {x, y} = ∅ := by
          simp only [act]; rw [ite_eq_right]; exact fun h => hr (h.1 x (by simp) y (by simp))
        rw [this, h0]; simp [readings, hr]
  let A : Finset (Finset X) := insert ∅ (F.powersetCard 2)
  have hA : ∀ e, ∀ p ∈ A, act e p ∈ A := by
    intro e p hp
    by_cases hc : (∀ a ∈ p, ∀ b ∈ p, read e a = read e b) ∧ (p.image (eff e)).card = 2
    · simp only [act, ite_eq_left hc]
      refine Finset.mem_insert_of_mem (Finset.mem_powersetCard.2 ⟨?_, hc.2⟩)
      rcases Finset.mem_insert.1 hp with rfl | hp
      · simp
      · exact Finset.image_subset_iff.2 fun a ha => hF e a ((Finset.mem_powersetCard.1 hp).1 ha)
    · simp only [act, ite_eq_right hc]; exact Finset.mem_insert_self _ _
  have hp : ({x, y} : Finset X) ∈ A := Finset.mem_insert_of_mem (Finset.mem_powersetCard.2
    ⟨by simp [Finset.insert_subset_iff, hx, hy], Finset.card_pair hne⟩)
  obtain ⟨u, hu⟩ : ∃ u, readings read eff u x ≠ readings read eff u y ∨ after eff u x = after eff u y := by
    by_contra hn; push Not at hn; exact h hn
  obtain ⟨v, hv, hG⟩ := exists_short (G := {∅}) hA hp ⟨u, (key u x y hne).2 hu⟩
  refine ⟨v, ?_, (key v x y hne).1 hG⟩
  have : A.card ≤ F.card.choose 2 + 1 := (Finset.card_insert_le _ _).trans (by rw [Finset.card_powersetCard])
  omega

theorem card_image_le_of {A B C : Type*} [DecidableEq B] [DecidableEq C] {F : Finset A} {f : A → B} {g : A → C}
    (h : ∀ x ∈ F, ∀ y ∈ F, f x = f y → g x = g y) : (F.image g).card ≤ (F.image f).card ∧
      ((∃ x ∈ F, ∃ y ∈ F, f x ≠ f y ∧ g x = g y) → (F.image g).card < (F.image f).card) := by
  classical
  obtain rfl | ⟨a₀, -⟩ := F.eq_empty_or_nonempty
  · simp
  have : Nonempty A := ⟨a₀⟩
  have hs (b) (hb : b ∈ F.image f) : ∃ a ∈ F, f a = b := Finset.mem_image.1 hb
  choose! s hs hs' using hs
  have him : (F.image f).image (g ∘ s) = F.image g := by
    ext c; simp only [Finset.mem_image, Function.comp, exists_exists_and_eq_and]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    rw [h _ (hs _ (Finset.mem_image_of_mem f ha)) a ha (hs' _ (Finset.mem_image_of_mem f ha))]
  refine ⟨him ▸ Finset.card_image_le, ?_⟩
  rintro ⟨x, hx, y, hy, hne, he⟩
  rw [← him]
  refine lt_of_le_of_ne Finset.card_image_le fun hc => hne ?_
  have fx := Finset.mem_image_of_mem f hx
  have fy := Finset.mem_image_of_mem f hy
  refine Finset.card_image_iff.1 hc fx fy ?_
  change g (s (f x)) = g (s (f y))
  rw [h _ (hs _ fx) x hx (hs' _ fx), h _ (hs _ fy) y hy (hs' _ fy), he]

theorem all_dealt {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) :
    ∃ w : List E, w.length ≤ (F.card - 1) * F.card.choose 2 ∧ ∀ x ∈ F, ∀ y ∈ F, Dealt read eff w x y := by
  classical
  let a : List E → ℕ := fun w => (F.image (readings read eff w)).card
  let b : List E → ℕ := fun w => (F.image fun x => (readings read eff w x, after eff w x)).card
  have ha (w v : List E) := card_image_le_of (F := F) (f := readings read eff (w ++ v)) (g := readings read eff w)
    fun x _ y _ h => (readings_append_inj h).1
  have hb (w v : List E) := card_image_le_of (F := F) (f := fun x => (readings read eff w x, after eff w x))
    (g := fun x => (readings read eff (w ++ v) x, after eff (w ++ v) x)) fun x _ y _ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [readings_append, after_append, h1, h2]
  have hab (w : List E) : a w ≤ b w := (card_image_le_of (F := F) (f := fun x => (readings read eff w x, after eff w x))
    (g := readings read eff w) fun x _ y _ h => (Prod.mk.inj h).1).1
  have key : ∀ k w, b w ≤ a w + k → ∃ v : List E, v.length ≤ k * F.card.choose 2 ∧
      ∀ x ∈ F, ∀ y ∈ F, Dealt read eff (w ++ v) x y := by
    intro k
    induction k with
    | zero =>
      intro w hw
      refine ⟨[], by simp, fun x hx y hy hr => .inl ?_⟩
      rw [List.append_nil] at hr ⊢
      by_contra hne
      have := (card_image_le_of (F := F) (f := fun x => (readings read eff w x, after eff w x))
        (g := readings read eff w) fun x _ y _ h => (Prod.mk.inj h).1).2
          ⟨x, hx, y, hy, fun h => hne (Prod.mk.inj h).2, hr⟩
      change a w < b w at this
      omega
    | succ k ih =>
      intro w hw
      by_cases hd : ∀ x ∈ F, ∀ y ∈ F, Dealt read eff w x y
      · exact ⟨[], by simp, by simpa using hd⟩
      · simp only [Dealt] at hd
        push Not at hd
        obtain ⟨x, hx, y, hy, hr, hne, hs⟩ := hd
        have hm (z) (hz : z ∈ F) := after_mem (F := (F : Set X)) (eff := eff) (fun e x hx => hF e x hx) w hz
        obtain ⟨v, hv, h⟩ := short_pair hF (hm x hx) (hm y hy) hne hs
        have h1 := (ha w v).1
        have h2 := (hb w v).1
        have hlt : b (w ++ v) ≤ a (w ++ v) + k := by
          by_cases hv' : readings read eff v (after eff w x) = readings read eff v (after eff w y)
          · have := (hb w v).2 ⟨x, hx, y, hy, fun h => hne (Prod.mk.inj h).2, by
              simp only [readings_append, after_append, hr, hv', h.resolve_left (not_not.2 hv')]⟩
            simp only [a, b] at *; omega
          · have := (ha w v).2 ⟨x, hx, y, hy, fun h => hv' (readings_append_inj h).2, hr⟩
            simp only [a, b] at *; omega
        obtain ⟨v', hv', h'⟩ := ih _ hlt
        refine ⟨v ++ v', ?_, by simpa using h'⟩
        rw [List.length_append, Nat.succ_mul]; omega
  obtain rfl | ⟨x, hx⟩ := F.eq_empty_or_nonempty
  · exact ⟨[], by simp, by simp⟩
  · obtain ⟨v, hv, h⟩ := key (F.card - 1) [] (by
      have h1 : b [] ≤ F.card := Finset.card_image_le
      have h2 : 0 < a [] := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hx⟩
      omega)
    exact ⟨v, hv, by simpa using h⟩

/-! ### The theorem -/

/-- First to states that can be returned to, then all pairs: the result settles whatever can be settled. -/
theorem settles_of_returns_of_dealt {F : Finset X} (hn : F.Nonempty) (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) {w₁ w₂ : List E}
    (h₁ : ∀ x ∈ F, Returns eff (after eff w₁ x)) (h₂ : ∀ x ∈ F, ∀ y ∈ F, Dealt read eff w₂ x y)
    (hI : Down I) (h : Win (exact read eff) (ForGood eff I) (F : Set X)) :
    ListSettles read eff F (ForGood eff I) (w₁ ++ w₂) := by
  have mem (w : List E) {x : X} (hx : x ∈ F) : after eff w x ∈ F :=
    after_mem (F := (F : Set X)) (fun e x hx => hF e x hx) w hx
  intro o
  by_cases hx : ∃ x ∈ F, readings read eff (w₁ ++ w₂) x = o
  swap
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨v, hv⟩ := list_of_win_twins hI rfl h {a} (by simpa using ha) ⟨a, rfl⟩ (by rintro _ rfl _ rfl u; rfl)
    refine forGood_down hI ?_ hv
    rintro _ ⟨x, hx', hr, -⟩; exact (hx ⟨x, hx', hr⟩).elim
  obtain ⟨x, hx, rfl⟩ := hx
  set p := after eff w₁ x with hp
  have hpF : p ∈ F := mem _ hx
  -- all that `w₂` can leave when it reads as from `p`
  let S : Set X := after eff w₂ '' {y | y ∈ F ∧ readings read eff w₂ y = readings read eff w₂ p}
  have hSF : S ⊆ F := by rintro _ ⟨y, hy, rfl⟩; exact mem _ hy.1
  have pairs : ∀ y ∈ S, ∀ z ∈ S, y = z ∨ Stuck read eff y z := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact h₂ y hy.1 z hz.1 (hy.2.trans hz.2.symm)
  have tw : ∀ y ∈ S, ∀ z ∈ S, Twins read eff y z := fun y hy z hz u => by
    rcases pairs y hy z hz with rfl | h
    exacts [rfl, (h u).1]
  have hpS : after eff w₂ p ∈ S := ⟨p, ⟨hpF, rfl⟩, rfl⟩
  obtain ⟨v, hv⟩ := list_of_win_twins hI rfl h S hSF ⟨_, hpS⟩ tw
  obtain ⟨t, ht⟩ := h₁ x hx (w₂ ++ v)
  have maps : Set.MapsTo (after eff (v ++ (t ++ w₂))) S S := fun y hy => by
    refine ⟨after eff (v ++ t) y, ⟨mem _ (hSF hy), ?_⟩, by simp only [after_append]⟩
    have := (tw y hy _ hpS).after (v ++ t) w₂
    rw [this, ← after_append]
    congr 1
    rw [← hp] at ht
    rw [← List.append_assoc, after_append, ht]
  have inj : Set.InjOn (after eff (v ++ (t ++ w₂))) S := fun y hy z hz he => by
    rcases pairs y hy z hz with h | h
    exacts [h, ((h _).2 he).elim]
  have back : after eff (v ++ (t ++ w₂)) '' S = S :=
    Set.eq_of_subset_of_ncard_le maps.image_subset (Set.InjOn.ncard_image inj).ge (F.finite_toSet.subset hSF)
  have hS : S ∈ ForGood eff I := by
    rw [← back, image_append]; exact forGood_after hv _
  refine forGood_down hI ?_ hS
  rintro _ ⟨y, hy, hr, rfl⟩
  exact ⟨after eff w₁ y, ⟨mem _ hy, (readings_append_inj hr).2⟩, (after_append _ _ _).symm⟩

/-- **One list for every question.**  In a system with `n` states there is one list of at most `(n³ - n) / 2` acts that
settles for good every question, with overlapping answers or not, that any strategy settles for good. -/
theorem one_list_for_every_question (read : E → X → O) (eff : E → X → X) {F : Finset X} (hn : F.Nonempty)
    (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) : ∃ w : List E, 2 * w.length ≤ F.card ^ 3 - F.card ∧
      ∀ I : Set (Set X), Down I → Win (exact read eff) (ForGood eff I) (F : Set X) →
        ListSettles read eff F (ForGood eff I) w := by
  obtain ⟨w₁, l₁, h₁⟩ := all_return hF
  obtain ⟨w₂, l₂, h₂⟩ := all_dealt (read := read) hF
  refine ⟨w₁ ++ w₂, ?_, fun I hI h => settles_of_returns_of_dealt hn hF h₁ h₂ hI h⟩
  rw [List.length_append]
  generalize F.card = n at *
  cases n with
  | zero => simp at l₁ l₂; simp [l₁, l₂]
  | succ m =>
    have hc : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel]
      rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
    simp only [Nat.add_sub_cancel] at *
    refine Nat.le_sub_of_add_le ?_
    nlinarith

/-- A list that settles is a strategy that settles. -/
theorem win_of_listSettles {J : Set (Set X)} (hJ : Down J) : ∀ (w : List E) (Γ : Set X),
    ListSettles read eff Γ J w → Win (exact read eff) J Γ
  | [], Γ, h => .goal (hJ (show Γ ⊆ post (lists read eff) [] [] Γ from fun x hx => ⟨x, hx, rfl, rfl⟩) (h []))
  | e :: w, Γ, h => by
    refine .step _ ⟨e, trivial, exact_open _ _ _ _, rfl⟩ ?_
    rintro _ ⟨o, rfl⟩
    refine win_of_listSettles hJ w _ fun l => hJ ?_ (h (o :: l))
    rintro _ ⟨_, ⟨x, hx, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨x, hx, rfl, rfl⟩

/-- For one question with any relation `R` of acceptable answers: a strategy exists iff a list of length at most
`(n³ - n) / 2` does. -/
theorem win_iff_short_list (read : E → X → O) (eff : E → X → X) {F : Finset X} (hn : F.Nonempty)
    (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) (R : X → Y → Prop) :
    Win (exact read eff) (ForGood eff (answers (reply R))) (F : Set X) ↔
      ∃ w : List E, 2 * w.length ≤ F.card ^ 3 - F.card ∧ ListSettles read eff F (ForGood eff (answers (reply R))) w := by
  obtain ⟨w, hl, h⟩ := one_list_for_every_question read eff hn hF
  exact ⟨fun hw => ⟨w, hl, h _ (answers_down _) hw⟩,
    fun ⟨w, _, hw⟩ => win_of_listSettles (forGood_down (answers_down _)) w _ hw⟩

end

/-! ## Two at a time no longer decides

A layer and one of three marks.  Act `false` reads the layer; act `true` moves to the upper layer.  Below, any answer but
the mark is acceptable; above, every answer is. -/

namespace Layers

def read (e : Bool) (x : Bool × Fin 3) : Bool := !e && x.1
def eff (e : Bool) (x : Bool × Fin 3) : Bool × Fin 3 := (x.1 || e, x.2)
def R (x : Bool × Fin 3) (y : Fin 3) : Prop := x.1 = true ∨ x.2 ≠ y

theorem stuck (b : Bool) {i j : Fin 3} (h : i ≠ j) : Stuck read eff (b, i) (b, j) := by
  intro u
  induction u generalizing b with
  | nil => exact ⟨rfl, by simpa using h⟩
  | cons e u ih => exact ⟨congrArg (_ :: ·) (ih (b || e)).1, (ih (b || e)).2⟩

/-- The list `[false]` does for every pair all that can be done, and every pair it leaves shares answers for good; it
does not settle the question, which `[false, true]` settles for good. -/
theorem pairs_do_not_decide :
    (∀ x ∈ (Set.univ : Set (Bool × Fin 3)), ∀ y ∈ (Set.univ : Set (Bool × Fin 3)), Dealt read eff [false] x y ∧
      (readings read eff [false] x = readings read eff [false] y → ∀ u, ∃ z, R (after eff u x) z ∧ R (after eff u y) z)) ∧
    ¬ ListSettles read eff Set.univ (ForGood eff (answers (reply R))) [false] ∧
      ListSettles read eff Set.univ (ForGood eff (answers (reply R))) [false, true] := by
  have mark (u : List Bool) (x : Bool × Fin 3) : (after eff u x).2 = x.2 := by
    induction u generalizing x with
    | nil => rfl
    | cons e u ih => exact ih _
  have up (u : List Bool) (x : Bool × Fin 3) (hx : x.1 = true) : (after eff u x).1 = true := by
    induction u generalizing x with
    | nil => exact hx
    | cons e u ih => exact ih _ (by simp [eff, hx])
  refine ⟨fun x _ y _ => ⟨fun h => ?_, fun _ u => ?_⟩, fun h => ?_, ?_⟩
  · obtain ⟨b, i⟩ := x
    obtain ⟨c, j⟩ := y
    obtain rfl : b = c := by simpa [readings, read] using h
    by_cases hij : i = j
    · subst hij; exact .inl rfl
    · exact .inr ((stuck b hij).after [false])
  · obtain ⟨z, h1, h2⟩ : ∃ z, x.2 ≠ z ∧ y.2 ≠ z := by generalize x.2 = i; generalize y.2 = j; revert i j; decide
    exact ⟨z, .inr (by rwa [mark]), .inr (by rwa [mark])⟩
  · obtain ⟨z, hz⟩ := listSettles_iff.1 h (false, 0) trivial []
    have := hz (false, z) trivial rfl
    simp [R, after, eff] at this
  · exact listSettles_iff.2 fun x _ u => ⟨0, fun x' _ _ => .inl (by
      rw [after_append]; exact up _ _ (by simp [after, eff]))⟩

end Layers

/-! ## If the start is known to lie in a part that the acts can leave: exponential, with single answers

`k` binary digits and two fixed states: `inr true` (safe) and `inr false` (lost).  `some j` carries into digit `j` and
loses every digit that is not as a carry needs; `none` makes digits `1` safe and digits `0` lost. -/

namespace Counter

abbrev St (k : ℕ) := Fin k × Bool ⊕ Bool

def eff {k : ℕ} : Option (Fin k) → St k → St k
  | _, .inr b => .inr b
  | none, .inl (_, b) => .inr b
  | some j, .inl (i, b) =>
      if i < j then (if b then .inl (i, false) else .inr false)
      else if i = j then (if b then .inr false else .inl (i, true)) else .inl (i, b)

def start (k : ℕ) : Finset (St k) := insert (.inr true) (Finset.univ.image fun i => .inl (i, false))

/-- "Is it lost?", settled for good, from `start k`, with no readings. -/
def Settles {k : ℕ} (w : List (Option (Fin k))) : Prop :=
  ListSettles (fun _ _ => ()) eff (start k : Set (St k)) (ForGood eff (told fun x => decide (x = .inr false))) w

theorem after_inr {k : ℕ} (w : List (Option (Fin k))) (b : Bool) : after eff w (.inr b : St k) = .inr b := by
  induction w with
  | nil => rfl
  | cons e w ih => cases e <;> exact ih

theorem readings_unit {k : ℕ} (w : List (Option (Fin k))) (x y : St k) :
    readings (fun _ _ => ()) eff w x = readings (fun _ _ => ()) eff w y :=
  List.ext_get (by simp [length_readings]) fun _ _ _ => rfl

theorem settles_iff {k : ℕ} (w : List (Option (Fin k))) :
    Settles w ↔ ∀ i, after eff w (.inl (i, false) : St k) = .inr true := by
  unfold Settles told
  rw [listSettles_iff]
  constructor
  · intro h i
    have key (u) : after eff (w ++ u) (.inl (i, false) : St k) ≠ .inr false := by
      obtain ⟨y, hy⟩ := h (.inr true) (by simp [start]) u
      have h1 := hy (.inr true) (by simp [start]) rfl
      have h2 := hy (.inl (i, false)) (by simp [start]) (readings_unit _ _ _)
      rw [after_inr] at h1
      intro hc
      rw [hc, ← h1] at h2
      simp at h2
    rcases hz : after eff w (.inl (i, false) : St k) with ⟨l, b⟩ | b
    · cases b
      · exact (key [none] (by rw [after_append, hz]; rfl)).elim
      · exact (key [some l] (by rw [after_append, hz]; simp [after, eff])).elim
    · cases b
      · exact (key [] (by simpa using hz)).elim
      · rfl
  · intro h x _ u
    refine ⟨false, fun x' hx' _ => ?_⟩
    have : after eff w x' = .inr true := by
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx') with rfl | hx'
      · exact after_inr _ _
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx'
        exact h i
    rw [after_append, this, after_inr]; simp

/-- The number whose digits are `c`. -/
def val (k : ℕ) (c : ℕ → Bool) : ℕ := ∑ i ∈ Finset.range k, if c i then 2 ^ i else 0

theorem val_ones (k : ℕ) {c : ℕ → Bool} (h : ∀ i < k, c i = true) : val k c + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih fun i hi => h i (by omega)
    unfold val at *
    rw [Finset.sum_range_succ, h k (by omega), pow_succ, ite_eq_left rfl]; omega

theorem val_lt (k : ℕ) (c : ℕ → Bool) : val k c < 2 ^ k := by
  rw [← val_ones k (c := fun _ => true) fun _ _ => rfl]
  exact Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ => by by_cases h : c i <;> simp [h])

def carry (j : ℕ) (c : ℕ → Bool) : ℕ → Bool := fun i => if i < j then false else if i = j then true else c i

theorem val_carry {k j : ℕ} (hj : j < k) {c : ℕ → Bool} (h : ∀ i < j, c i = true) (h0 : c j = false) :
    val k (carry j c) = val k c + 1 := by
  induction k, hj using Nat.le_induction with
  | base =>
    have := val_ones j h
    unfold val at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi => by simp [carry, Finset.mem_range.1 hi]), h0]
    simp [carry]; omega
  | succ k hk ih =>
    unfold val at *
    have hk' : j < k := hk
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have : carry j c k = c k := by simp [carry, hk'.not_gt, hk'.ne']
    rw [this]; omega

theorem eff_carry {k : ℕ} (j : Fin k) {c : ℕ → Bool} (h : ∀ i < (j : ℕ), c i = true) (h0 : c j = false) (i : Fin k) :
    eff (some j) (.inl (i, c i) : St k) = .inl (i, carry j c i) := by
  rcases lt_trichotomy i j with h' | rfl | h'
  · have : (i : ℕ) < j := h'
    simp [eff, carry, h', this, h i this]
  · simp [eff, carry, h0]
  · have h1 : ¬ (i : ℕ) < j := by have : (j : ℕ) < i := h'; omega
    have h2 : (i : ℕ) ≠ j := by have : (j : ℕ) < i := h'; omega
    simp [eff, carry, h'.not_gt, h'.ne', h1, h2]

theorem long {k : ℕ} (hk : 0 < k) : ∀ (w : List (Option (Fin k))) (c : ℕ → Bool),
    (∀ i : Fin k, after eff w (.inl (i, c i) : St k) = .inr true) → 2 ^ k ≤ w.length + val k c
  | [], c, h => by have := h ⟨0, hk⟩; simp at this
  | none :: w, c, h => by
    have := val_ones k (c := c) fun i hi => by
      have := h ⟨i, hi⟩
      rw [after_cons] at this
      change after eff w (.inr (c i)) = _ at this
      rw [after_inr] at this
      exact Sum.inr.inj this
    rw [List.length_cons]; omega
  | some j :: w, c, h => by
    have lost (x : St k) (hx : after eff (some j :: w) x = .inr true) : eff (some j) x ≠ .inr false := fun he => by
      rw [after_cons, he, after_inr] at hx; simp at hx
    have h1 (i : ℕ) (hi : i < (j : ℕ)) : c i = true := by
      by_contra hc
      have hi' : (⟨i, hi.trans j.2⟩ : Fin k) < j := hi
      exact lost _ (h ⟨i, hi.trans j.2⟩) (by simp [eff, hi', hc])
    have h0 : c j = false := by
      by_contra hc
      exact lost _ (h j) (by simp [eff, hc])
    have := long hk w (carry j c) fun i => by rw [← eff_carry j h1 h0 i]; exact h i
    rw [val_carry j.2 h1 h0] at this
    rw [List.length_cons]; omega

theorem reach {k : ℕ} : ∀ (m : ℕ) (c : ℕ → Bool), val k c + m = 2 ^ k →
    ∃ w : List (Option (Fin k)), w.length = m ∧ ∀ i : Fin k, after eff w (.inl (i, c i) : St k) = .inr true := by
  intro m
  induction m with
  | zero => intro c h; have := val_lt k c; omega
  | succ m ih =>
    intro c h
    by_cases hc : ∀ i < k, c i = true
    · have hv := val_ones k hc
      obtain rfl : m = 0 := by omega
      exact ⟨[none], rfl, fun i => by simp [after, eff, hc i i.2]⟩
    · push Not at hc
      classical
      obtain ⟨hj, h0⟩ := Nat.find_spec hc
      have h1 : ∀ i < Nat.find hc, c i = true := fun i hi => by
        have := Nat.find_min hc hi
        push Not at this
        exact this (hi.trans hj)
      have h0 : c (Nat.find hc) = false := by simpa using h0
      obtain ⟨w, hw, hw'⟩ := ih (carry (Nat.find hc) c) (by rw [val_carry hj h1 h0]; omega)
      refine ⟨some ⟨_, hj⟩ :: w, by simp [hw], fun i => ?_⟩
      rw [after_cons, eff_carry ⟨_, hj⟩ h1 h0]; exact hw' i

/-- **`2k + 2` states, single answers, no readings, start in a part the acts leave: the shortest list has `2 ^ k` acts.** -/
theorem exponential {k : ℕ} (hk : 0 < k) : Fintype.card (St k) = 2 * k + 2 ∧
    (∃ w : List (Option (Fin k)), w.length = 2 ^ k ∧ Settles w) ∧
      ∀ w : List (Option (Fin k)), Settles w → 2 ^ k ≤ w.length := by
  have h0 : val k (fun _ => false) = 0 := by simp [val]
  refine ⟨by simp; ring, ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, h⟩ := reach (2 ^ k) (fun _ => false) (by rw [h0, zero_add])
    exact ⟨w, hw, (settles_iff w).2 h⟩
  · have := long hk w (fun _ => false) ((settles_iff w).1 hw)
    rwa [h0, add_zero] at this

end Counter

end Successor

#print axioms Successor.one_list_for_every_question
#print axioms Successor.win_iff_short_list
#print axioms Successor.listSettles_iff
#print axioms Successor.Layers.pairs_do_not_decide
#print axioms Successor.Counter.exponential
