import B2Tell
set_option autoImplicit false

/-! # Stage 1, continued. Change.
A test reports and may change the situation.  What is demanded may concern the situation reached, and may be demanded
at every later moment.  Still no answers. -/
namespace Rival

/-- Tests report and act. -/
structure Sys (S E Y : Type*) where
  read : E → S → Y
  act : E → S → S

/-- A course of inquiry chosen as one goes. -/
inductive Plan (E Y A : Type*)
  | ret (a : A) : Plan E Y A
  | ask (e : E) (k : Y → Plan E Y A) : Plan E Y A

namespace Sys
variable {S E Y A : Type*} (M : Sys S E Y)

/-- Carry out a fixed list of tests: where it ends, and what it reports. -/
def go : List E → S → S
  | [], x => x
  | e :: w, x => go w (M.act e x)
def out : List E → S → List Y
  | [], _ => []
  | e :: w, x => M.read e x :: out w (M.act e x)

/-- The same for a plan, and the list of tests it carries out. -/
def fin : Plan E Y A → S → S
  | .ret _, x => x
  | .ask e k, x => fin (k (M.read e x)) (M.act e x)
def log : Plan E Y A → S → List Y
  | .ret _, _ => []
  | .ask e k, x => M.read e x :: log (k (M.read e x)) (M.act e x)
def route : Plan E Y A → S → List E
  | .ret _, _ => []
  | .ask e k, x => e :: route (k (M.read e x)) (M.act e x)

theorem go_append (u v : List E) : ∀ x, M.go (u ++ v) x = M.go v (M.go u x) := by
  induction u with
  | nil => intro x; rfl
  | cons e u ih => intro x; exact ih _

theorem out_append_eq (u v : List E) : ∀ x y, M.out (u ++ v) x = M.out (u ++ v) y ↔
    M.out u x = M.out u y ∧ M.out v (M.go u x) = M.out v (M.go u y) := by
  induction u with
  | nil => intro x y; simp [out, go]
  | cons e u ih => intro x y; simp only [List.cons_append, out, go, List.cons.injEq, ih, and_assoc]

theorem go_mem {F : Set S} (hF : ∀ e, ∀ x ∈ F, M.act e x ∈ F) (w : List E) : ∀ x ∈ F, M.go w x ∈ F := by
  induction w with
  | nil => exact fun x h => h
  | cons e w ih => exact fun x h => ih _ (hF e x h)

/-- A difference that is there now or can be brought out by some later course of tests. -/
def Later (D : Dist S) : Dist S := fun x y => ∃ w, D (M.go w x) (M.go w y)

/-- A demand is kept when what is not demanded now is not demanded after any test. -/
def Kept (D : Dist S) : Prop := ∀ e x y, ¬ D x y → ¬ D (M.act e x) (M.act e y)

variable {M}
theorem later_kept (D : Dist S) : M.Kept (M.Later D) := fun e _ _ h ⟨w, k⟩ => h ⟨e :: w, k⟩
theorem Kept.go {D : Dist S} (h : M.Kept D) (w : List E) : ∀ x y, ¬ D x y → ¬ D (M.go w x) (M.go w y) := by
  induction w with
  | nil => exact fun x y k => k
  | cons e w ih => exact fun x y k => ih _ _ (h e x y k)
theorem Kept.later_iff {D : Dist S} (h : M.Kept D) (x y : S) : M.Later D x y ↔ D x y :=
  ⟨fun ⟨w, k⟩ => by_contra fun n => h.go w x y n k, fun k => ⟨[], k⟩⟩

theorem same_route (p : Plan E Y A) : ∀ x y, M.out (M.route p x) x = M.out (M.route p x) y →
    M.route p y = M.route p x ∧ M.log p x = M.log p y := by
  induction p with
  | ret a => exact fun _ _ _ => ⟨rfl, rfl⟩
  | ask e k ih =>
    intro x y h
    simp only [route, out, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ _ h2
    simp only [route, log, ← h1]; exact ⟨congrArg _ this.1, congrArg _ this.2⟩

theorem route_eq_of_log (p : Plan E Y A) : ∀ x y, M.log p x = M.log p y → M.route p x = M.route p y := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | ask e k ih =>
    intro x y h
    simp only [log, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [route]; rw [← h1] at h2 ⊢; exact congrArg _ (ih _ _ _ h2)

theorem fin_eq_go (p : Plan E Y A) : ∀ x, M.fin p x = M.go (M.route p x) x := by
  induction p with
  | ret a => exact fun _ => rfl
  | ask e k ih => exact fun x => ih _ _

/-- A fixed list as a plan. -/
def _root_.Rival.Plan.fixed : List E → Plan E Y Unit
  | [] => .ret ()
  | e :: w => .ask e fun _ => Plan.fixed w

theorem fixed_eq (w : List E) : ∀ x, M.log (Plan.fixed w) x = M.out w x ∧ M.fin (Plan.fixed w) x = M.go w x := by
  induction w with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons e w ih => exact fun x => ⟨congrArg _ (ih _).1, (ih _).2⟩

variable (M)
/-- After `p`, origins in `F` that gave the same reports have ended where nothing is in demand between them. -/
def Settles (F : Set S) (D : Dist S) (p : Plan E Y A) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, M.log p x = M.log p y → ¬ D (M.fin p x) (M.fin p y)
/-- The same for a fixed list. -/
def ListSettles (F : Set S) (D : Dist S) (w : List E) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, M.out w x = M.out w y → ¬ D (M.go w x) (M.go w y)
variable {M}

theorem settles_fixed {F : Set S} {D : Dist S} {w : List E} : M.Settles F D (Plan.fixed w) ↔ M.ListSettles F D w := by
  simp only [Settles, ListSettles, fixed_eq]

/-- If nothing can change any more, what is settled now is settled for good. -/
theorem ListSettles.for_good {F : Set S} {D : Dist S} {w : List E} (h : M.ListSettles F D w)
    (hf : ∀ x ∈ F, ∀ e, M.act e (M.go w x) = M.go w x) : M.ListSettles F (M.Later D) w := by
  have : ∀ x ∈ F, ∀ u, M.go u (M.go w x) = M.go w x := by
    intro x hx u
    induction u with
    | nil => rfl
    | cons e u ih => simp only [go, hf x hx e]; exact ih
  rintro x hx y hy o ⟨u, k⟩
  rw [this x hx, this y hy] at k; exact h x hx y hy o k

/-- Kept demands settled one after the other are settled together; no finiteness. -/
theorem ListSettles.append {F : Set S} {D D' : Dist S} {w w' : List E} (hF : ∀ e, ∀ x ∈ F, M.act e x ∈ F)
    (hD : M.Kept D) (h : M.ListSettles F D w) (h' : M.ListSettles F D' w') :
    M.ListSettles F (pool D D') (w ++ w') := by
  intro x hx y hy o
  rw [out_append_eq] at o
  rw [go_append, go_append]
  rintro (d | d)
  · exact hD.go w' _ _ (h x hx y hy o.1) d
  · exact h' _ (M.go_mem hF w x hx) _ (M.go_mem hF w y hy) o.2 d

/-! ### From pairs to one list -/

/-- A reachable property is reached by a word shorter than the number of situations. -/
theorem short_reach {G : Set S} (hG : G.Finite) (hc : ∀ e, ∀ x ∈ G, M.act e x ∈ G) {P : S → Prop} {x : S} (hx : x ∈ G)
    (h : ∃ w, P (M.go w x)) : ∃ w, P (M.go w x) ∧ w.length < G.ncard := by
  classical
  have h' : ∃ n, ∃ w : List E, w.length = n ∧ P (M.go w x) := h.elim fun w k => ⟨_, w, rfl, k⟩
  obtain ⟨w, hw, k⟩ := Nat.find_spec h'
  refine ⟨w, k, not_le.1 fun hle => ?_⟩
  obtain ⟨i, hi, j, hj, hij, e⟩ : ∃ i ∈ Finset.range (w.length + 1), ∃ j ∈ Finset.range (w.length + 1), i ≠ j ∧
      M.go (w.take i) x = M.go (w.take j) x :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := hG.toFinset)
      (by rw [Finset.card_range, ← Set.ncard_eq_toFinset_card G hG]; omega)
      fun i _ => by simpa using M.go_mem hc _ x hx
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm e.symm (by omega)
  have hj := Finset.mem_range.1 hj
  refine Nat.find_min h' (m := (w.take i ++ w.drop j).length) ?_ ⟨_, rfl, ?_⟩
  · rw [← hw]; simp; omega
  · rw [go_append, e, ← go_append, List.take_append_drop]; exact k

/-- Two copies run side by side. -/
def twice (M : Sys S E Y) : Sys (S × S) E (Y × Y) := ⟨fun e z => (M.read e z.1, M.read e z.2), fun e z => (M.act e z.1, M.act e z.2)⟩
theorem go_twice (w : List E) : ∀ x y, M.twice.go w (x, y) = (M.go w x, M.go w y) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons e w ih => exact fun x y => ih _ _

theorem short_pair {F : Set S} (hF : F.Finite) (hc : ∀ e, ∀ x ∈ F, M.act e x ∈ F) {D : Dist S} {x y : S} (hx : x ∈ F)
    (hy : y ∈ F) (h : ∃ v, M.out v x = M.out v y → ¬ D (M.go v x) (M.go v y)) :
    ∃ v, (M.out v x = M.out v y → ¬ D (M.go v x) (M.go v y)) ∧ v.length ≤ F.ncard * F.ncard := by
  obtain ⟨v, hv⟩ := h
  have : ∃ w, (fun z : S × S => (∃ e, M.read e z.1 ≠ M.read e z.2) ∨ ¬ D z.1 z.2) (M.twice.go w (x, y)) := by
    clear hx hy
    induction v generalizing x y with
    | nil => exact ⟨[], .inr (hv rfl)⟩
    | cons e v ih =>
      by_cases k : M.read e x = M.read e y
      · obtain ⟨w, hw⟩ := ih (x := M.act e x) (y := M.act e y) fun o => hv (by simp only [out, k, o])
        exact ⟨e :: w, hw⟩
      · exact ⟨[], .inl ⟨e, k⟩⟩
  obtain ⟨w, hw, hl⟩ := short_reach (M := M.twice)
    (P := fun z : S × S => (∃ e, M.read e z.1 ≠ M.read e z.2) ∨ ¬ D z.1 z.2) (hF.prod hF) (fun e z hz => ⟨hc e _ hz.1, hc e _ hz.2⟩) (Set.mk_mem_prod hx hy) this
  rw [Set.ncard_prod] at hl
  rw [go_twice] at hw
  rcases hw with ⟨e, he⟩ | hw
  · exact ⟨w ++ [e], fun o => absurd ((M.out_append_eq _ _ _ _).1 o).2 (by simpa [out] using he), by simp; omega⟩
  · exact ⟨w, fun _ => hw, hl.le⟩

/-- **One list for all pairs.**  Finitely many situations, closed under the tests; a kept demand of any kind.  If each
two situations can be dealt with by some list, one list deals with all, within the fourth power of their number. -/
theorem list_of_pairs {F : Set S} (hF : F.Finite) (hc : ∀ e, ∀ x ∈ F, M.act e x ∈ F) {D : Dist S} (hD : M.Kept D)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ v, M.out v x = M.out v y → ¬ D (M.go v x) (M.go v y)) :
    ∃ w, w.length ≤ F.ncard * F.ncard * (F.ncard * F.ncard) ∧ M.ListSettles F D w := by
  have key : ∀ L : List (S × S), (∀ p ∈ L, p.1 ∈ F ∧ p.2 ∈ F) → ∃ w, w.length ≤ L.length * (F.ncard * F.ncard) ∧
      ∀ p ∈ L, M.out w p.1 = M.out w p.2 → ¬ D (M.go w p.1) (M.go w p.2) := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], by simp, by simp⟩
    | cons p L ih =>
      intro hL
      obtain ⟨w, hl, hw⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hp := hL p (by simp)
      have h1 := M.go_mem hc w _ hp.1
      have h2 := M.go_mem hc w _ hp.2
      obtain ⟨v, hv, hvl⟩ := short_pair hF hc h1 h2 (h _ h1 _ h2)
      refine ⟨w ++ v, by simp only [List.length_append, List.length_cons]; nlinarith, fun q hq o => ?_⟩
      rw [out_append_eq] at o
      rw [go_append, go_append]
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hv o.2
      · exact hD.go v _ _ (hw q hq o.1)
  obtain ⟨w, hl, hw⟩ := key (hF.prod hF).toFinset.toList fun p hp => by simpa using hp
  refine ⟨w, ?_, fun x hx y hy => hw (x, y) (by simp [hx, hy])⟩
  rwa [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ (hF.prod hF), Set.ncard_prod] at hl

/-- Choosing as one goes adds nothing here: a plan exists iff each two situations can be dealt with by a list. -/
theorem plan_iff_pairs {F : Set S} (hF : F.Finite) (hc : ∀ e, ∀ x ∈ F, M.act e x ∈ F) {D : Dist S} (hD : M.Kept D) :
    (∃ p : Plan E Y Unit, M.Settles F D p) ↔
      ∀ x ∈ F, ∀ y ∈ F, ∃ v, M.out v x = M.out v y → ¬ D (M.go v x) (M.go v y) := by
  constructor
  · rintro ⟨p, h⟩ x hx y hy
    refine ⟨M.route p x, fun o => ?_⟩
    have := same_route p x y o
    have k := h x hx y hy this.2
    rwa [fin_eq_go, fin_eq_go, this.1] at k
  · intro h
    obtain ⟨w, -, hw⟩ := list_of_pairs hF hc hD h
    exact ⟨_, settles_fixed.2 hw⟩

end Sys

/-- A family of transformations with no reports: one word makes the start irrelevant to `f` for ever iff for each two
starts some word does. -/
theorem forget_iff {S E O : Type*} [Finite S] (act : E → S → S) (f : S → O) :
    let M : Sys S E Unit := ⟨fun _ _ => (), act⟩
    (∃ w, w.length ≤ Nat.card S ^ 4 ∧ ∀ x y, ¬ M.Later (seen f) (M.go w x) (M.go w y)) ↔
      ∀ x y, ∃ w, ¬ M.Later (seen f) (M.go w x) (M.go w y) := by
  intro M
  refine ⟨fun ⟨w, _, h⟩ x y => ⟨w, h x y⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := Sys.list_of_pairs (M := M) Set.finite_univ (fun _ _ _ => trivial)
    (Sys.later_kept (seen f)) fun x _ y _ => (h x y).imp fun _ k _ => k
  refine ⟨w, by rw [Set.ncard_univ] at hl; exact hl.trans_eq (by ring), fun x y => hw x trivial y trivial ?_⟩
  have : ∀ (w : List E) x y, M.out w x = M.out w y := by
    intro w; induction w with
    | nil => exact fun _ _ => rfl
    | cons e w ih => exact fun x y => congrArg (List.cons ()) (ih _ _)
  exact this w x y

end Rival
