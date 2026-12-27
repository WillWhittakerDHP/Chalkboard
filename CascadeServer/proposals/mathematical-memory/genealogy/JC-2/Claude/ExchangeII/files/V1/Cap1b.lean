import Further
/-! B1: items 9 to 18, second trial. -/
set_option autoImplicit false
namespace V1
open Acts
/-- 13, 18(d): on finite states, the same answers after every later exclusion iff the same smallest unsettled parts. -/
theorem same_later_iff {X : Type} {I : Set (Set X)} (hI : Down I) {Γ Δ : Set X} (hΓ : Γ.Finite) (hΔ : Δ.Finite) :
    (∀ N, Γ ∩ N ∈ I ↔ Δ ∩ N ∈ I) ↔ least Iᶜ Γ = least Iᶜ Δ := by
  have key {Γ : Set X} (hΓ : Γ.Finite) (N : Set X) : Γ ∩ N ∉ I ↔ ∃ P ∈ least Iᶜ Γ, P ⊆ N :=
    (mem_iff_least hI.upper (hΓ.subset Set.inter_subset_left)).trans
      ⟨fun ⟨P, h, m⟩ => ⟨P, ⟨h.trans Set.inter_subset_left, m⟩, h.trans Set.inter_subset_right⟩,
        fun ⟨P, h, k⟩ => ⟨P, Set.subset_inter h.1 k, h.2⟩⟩
  constructor
  · intro h
    have one {Γ Δ : Set X} (hΓ : Γ.Finite) (hΔ : Δ.Finite) (h : ∀ N, Γ ∩ N ∈ I ↔ Δ ∩ N ∈ I) : least Iᶜ Γ ⊆ least Iᶜ Δ := by
      intro P hP
      obtain ⟨Q, hQ, hs⟩ := (key hΔ P).1 (mt (h P).2 ((key hΓ P).2 ⟨P, hP, subset_rfl⟩))
      exact (hP.2.eq_of_le hQ.2.prop hs) ▸ hQ
    exact (one hΓ hΔ h).antisymm (one hΔ hΓ fun N => (h N).symm)
  · intro h N; rw [← not_iff_not, key hΓ, key hΔ, h]
/-- 18(a): a fixed set of tests suffices on a finite family iff it splits every smallest unsettled part. -/
theorem enough_iff_least {X E O : Type} {t : E → X → O} {I : Set (Set X)} (hI : Down I) (h0 : ∅ ∈ I) {Γ : Set X} (hΓ : Γ.Finite) (J : Set E) :
    Enough t J Γ I ↔ ∀ P ∈ least Iᶜ Γ, ∃ e ∈ J, ∃ x ∈ P, ∃ y ∈ P, t e x ≠ t e y := by
  simp only [Enough, post_joint]
  constructor
  · intro h P hP; by_contra hn; push Not at hn
    obtain ⟨x, hx⟩ : P.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hP.2.prop (e ▸ h0)
    exact hP.2.prop (hI (show P ⊆ {y | y ∈ Γ ∧ ∀ e ∈ J, t e y = t e x} from fun y hy => ⟨hP.1 hy, fun e he => hn e he y hy x hx⟩) (h x (hP.1 hx)))
  · intro h x hx; by_contra hn
    obtain ⟨P, hP, m⟩ := (mem_iff_least hI.upper (C := {y | y ∈ Γ ∧ ∀ e ∈ J, t e y = t e x}) (hΓ.subset fun _ hy => hy.1)).1 hn
    obtain ⟨e, he, a, ha, b, hb, hne⟩ := h P ⟨fun y hy => (hP hy).1, m⟩
    exact hne (((hP ha).2 e he).trans ((hP hb).2 e he).symm)
/-- 16, last clause: no act alters any reading, finitely many acts. -/
theorem all_at_once {X E O : Type} {read : E → X → O} {eff : E → X → X} (h : ∀ e e' x, read e' (eff e x) = read e' x) (w : List E)
    (hw : ∀ e, e ∈ w) (p : Plan E O) (x y : X) (hr : readings read eff w x = readings read eff w y) :
    p.trace read eff x = p.trace read eff y := by
  have map : ∀ (w : List E) x, readings read eff w x = w.map fun e => read e x := by
    intro w; induction w with
    | nil => exact fun _ => rfl
    | cons e w ih => exact fun x => by simp [readings, ih, h]
  have hr : ∀ e, read e x = read e y := fun e => by rw [map, map] at hr; exact List.map_inj_left.1 hr e (hw e)
  refine (Plan.trace_eq_of_readings p (y := x) (x := y) ?_)
  rw [map, map]; exact List.map_congr_left fun e _ => (hr e).symm
/-- 17: "yes at date `t`" is a reply; exclusion keeps it, the passage of time need not. -/
theorem dated {H : Type} (yes : H → ℕ → Prop) (t : ℕ) {Γ Δ : Set H} (h : Δ ⊆ Γ) (k : Open (reply yes) t Γ) : Open (reply yes) t Δ :=
  fun x hx => k x (h hx)
theorem not_later : Open (reply fun (h t : ℕ) => t < h) 0 {1} ∧ ¬ Open (reply fun (h t : ℕ) => t < h) 1 {1} := by simp [open_reply]
end V1
#print axioms V1.same_later_iff
#print axioms V1.enough_iff_least
#print axioms V1.all_at_once
#print axioms V1.not_later
