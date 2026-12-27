import CascadeMemory.Withdrawal.FiniteReasons
set_option autoImplicit false
namespace D2.P07
open Cascade.Withdrawal Cascade.Withdrawal.FiniteReasons Cardinal

variable {α : Type}

/-- The union of the sets `R b`, `b ∈ B`. -/
def image {β : Type} (R : β → α → Prop) (B : Set β) : Set α := {x | ∃ b ∈ B, R b x}

theorem image_mono {β : Type} (R : β → α → Prop) {B B' : Set β} (h : B ⊆ B') : image R B ⊆ image R B' :=
  fun _ ⟨b, hb, hx⟩ => ⟨b, h hb, hx⟩

theorem compact_preimage {U : Set (Set α)} (hc : Compact U) {β : Type} (R : β → α → Prop)
    (hU : IsUpperSet U) : Compact {B | image R B ∈ U} := by
  intro B hB
  obtain ⟨T, hT, hf, hTU⟩ := hc _ hB
  have hT' : ∀ x ∈ T, ∃ b, b ∈ B ∧ R b x := fun x hx => hT hx
  by_cases hβ : Nonempty β
  · choose! f h1 h2 using hT'
    exact ⟨f '' T, Set.image_subset_iff.2 h1, hf.image f, hU (fun x hx => ⟨f x, ⟨x, hx, rfl⟩, h2 x hx⟩) hTU⟩
  · refine ⟨∅, B.empty_subset, Set.finite_empty, hU (fun x hx => ?_) hTU⟩
    exact absurd ⟨(hT' x hx).choose⟩ hβ

/-- Finite witnessing is exactly the part of minimal completeness that survives regrouping the premises. -/
theorem compact_iff_minComplete_images {U : Set (Set α)} (hU : IsUpperSet U) :
    Compact U ↔ ∀ (β : Type) (R : β → α → Prop), MinComplete {B | image R B ∈ U} Set.univ := by
  refine ⟨fun hc β R => minComplete_of_compact (compact_preimage hc R hU) _, fun h T₀ hT₀ => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨T, ⟨hTT, hTU⟩, hmin⟩ := (InvImage.wf (fun T : Set α => #T) Cardinal.lt_wf).has_min
    {T | T ⊆ T₀ ∧ T ∈ U} ⟨T₀, subset_rfl, hT₀⟩
  have hfin : ∀ S ⊆ T, S.Finite → S ∉ U := fun S hS hf => hno S (hS.trans hTT) hf
  have hsmall : ∀ S ⊆ T, #S < #T → S ∉ U := fun S hS hlt hSU => hmin S ⟨hS.trans hTT, hSU⟩ hlt
  have hinf : ℵ₀ ≤ #T := by
    by_contra hlt
    exact hfin T subset_rfl (Cardinal.lt_aleph0_iff_set_finite.1 (not_le.1 hlt)) hTU
  obtain ⟨r, hwo, hr⟩ := Cardinal.exists_ord_eq T
  let R : T → α → Prop := fun b x => ∃ hx : x ∈ T, ¬ r b ⟨x, hx⟩
  have himT : ∀ B, image R B ⊆ T := fun B x ⟨_, _, hx, _⟩ => hx
  have hall : (Set.univ : Set T) ∈ {B | image R B ∈ U} :=
    hU (show T ⊆ image R Set.univ from fun x hx => ⟨⟨x, hx⟩, trivial, hx, irrefl _⟩) hTU
  obtain ⟨G, -, hG, hGmin⟩ := h T R Set.univ subset_rfl hall
  obtain ⟨g, hg⟩ : G.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hfin _ (himT ∅) (by
      have : image R (∅ : Set T) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨b, hb, _⟩ => hb
      rw [this]; exact Set.finite_empty) hG
  by_cases hex : ∃ g' ∈ G, r g g'
  · obtain ⟨g', hg', hgg⟩ := hex
    refine hGmin (G \ {g}) (Set.sdiff_singleton_ssubset.2 hg) (hU ?_ hG)
    rintro x ⟨b, hb, hx, hbx⟩
    by_cases e : b = g
    · subst e
      refine ⟨g', ⟨hg', ?_⟩, hx, fun k => hbx (_root_.trans hgg k)⟩
      rintro rfl
      exact irrefl _ hgg
    · exact ⟨b, ⟨hb, e⟩, hx, hbx⟩
  · push Not at hex
    refine hsmall _ (himT G) ?_ hG
    have hsub : image R G ⊆ Subtype.val '' {y | r y g} ∪ {g.1} := by
      rintro x ⟨b, hb, hx, hbx⟩
      rcases trichotomous_of r ⟨x, hx⟩ g with k | k | k
      · exact .inl ⟨_, k, rfl⟩
      · exact .inr (congrArg Subtype.val k)
      · rcases trichotomous_of r b g with l | l | l
        · exact absurd (_root_.trans l k) hbx
        · exact absurd (l ▸ k) hbx
        · exact absurd l (hex b hb)
    refine (Cardinal.mk_le_mk_of_subset hsub).trans_lt ((Cardinal.mk_union_le _ _).trans_lt ?_)
    refine Cardinal.add_lt_of_lt hinf (Cardinal.mk_image_le.trans_lt ?_) ?_
    · exact Cardinal.card_typein_lt (r := r) g hr
    · rw [Cardinal.mk_singleton]; exact one_lt_aleph0.trans_le hinf

/-- With finitary rules, however the starting facts are grouped into packets, every sufficient collection of packets
contains a minimal one. -/
theorem minComplete_packets (F : Set α →o Set α) (h : ∀ s, Compact {D | s ∈ F D}) (s : α) {β : Type}
    (R : β → α → Prop) (C : Set β) : MinComplete {B | s ∈ reach F (image R B)} C :=
  minComplete_of_compact (compact_preimage (compact_reach F h s) R fun _ _ k hs => reach_mono F k hs) C

/-- And this is exactly finite derivability. -/
theorem compact_reach_iff_packets (F : Set α →o Set α) (s : α) :
    Compact {A | s ∈ reach F A} ↔ ∀ (β : Type) (R : β → α → Prop),
      MinComplete {B | s ∈ reach F (image R B)} Set.univ :=
  compact_iff_minComplete_images (U := {A | s ∈ reach F A}) fun _ _ k hs => reach_mono F k hs

/-! ## Minimal completeness of each step does not pass to the closure -/

inductive V | a (n : ℕ) | b (n : ℕ) | t

/-- `b n` follows from any one `a m`, `m ≥ n`; `t` follows from all `b n` together. -/
def F : Set V →o Set V where
  toFun D := {v | match v with
    | .a _ => False
    | .b n => ∃ m ≥ n, V.a m ∈ D
    | .t => ∀ n, V.b n ∈ D}
  monotone' D E h v hv := by
    cases v with
    | a => exact hv
    | b n => obtain ⟨m, hm, k⟩ := hv; exact ⟨m, hm, h k⟩
    | t => exact fun n => h (hv n)

theorem step_minComplete (s : V) (C : Set V) : MinComplete {D | s ∈ F D} C := by
  intro D _ hD
  cases s with
  | a => exact hD.elim
  | b n =>
    obtain ⟨m, hm, k⟩ := hD
    refine ⟨{V.a m}, Set.singleton_subset_iff.2 k, ⟨m, hm, rfl⟩, fun E hE hx => ?_⟩
    rw [Set.ssubset_singleton_iff] at hE
    subst hE
    obtain ⟨_, _, h⟩ := hx
    exact h
  | t =>
    refine ⟨Set.range V.b, Set.range_subset_iff.2 hD, fun n => ⟨n, rfl⟩, fun E hE hx => hE.2 ?_⟩
    exact Set.range_subset_iff.2 hx

theorem t_mem_reach {G : Set V} (hG : G ⊆ Set.range V.a) : V.t ∈ reach F G ↔ ∀ n, ∃ m ≥ n, V.a m ∈ G := by
  constructor
  · intro h
    let X : Set V := {v | match v with
      | .a n => V.a n ∈ G
      | .b n => ∃ m ≥ n, V.a m ∈ G
      | .t => ∀ n, ∃ m ≥ n, V.a m ∈ G}
    have hX : reach F G ⊆ X := by
      refine OrderHom.lfp_le _ (a := X) ?_
      rintro v (hv | hv)
      · obtain ⟨n, rfl⟩ := hG hv; exact hv
      · cases v with
        | a => exact hv.elim
        | b n => exact hv
        | t => exact hv
    exact hX h
  · intro h
    have k := union_subset_reach F G
    exact k (.inr fun n => k (.inr (let ⟨m, hm, hx⟩ := h n; ⟨m, hm, k (.inl hx)⟩)))

theorem reach_not_minComplete : ¬ MinComplete {A | V.t ∈ reach F A} Set.univ := by
  intro hc
  obtain ⟨G, hG, hGt, hmin⟩ := hc (Set.range V.a) (Set.subset_univ _)
    ((t_mem_reach subset_rfl).2 fun n => ⟨n, le_rfl, n, rfl⟩)
  have h := (t_mem_reach hG).1 hGt
  obtain ⟨k, -, hk⟩ := h 0
  refine hmin (G \ {V.a k}) (Set.sdiff_singleton_ssubset.2 hk)
    ((t_mem_reach (Set.sdiff_subset.trans hG)).2 fun n => ?_)
  obtain ⟨m, hm, hx⟩ := h (max n (k + 1))
  refine ⟨m, (le_max_left _ _).trans hm, hx, fun e => ?_⟩
  have e' : m = k := V.a.inj e
  have := (le_max_right n (k + 1)).trans hm
  omega
end D2.P07
#print axioms D2.P07.compact_iff_minComplete_images
#print axioms D2.P07.minComplete_packets
#print axioms D2.P07.compact_reach_iff_packets
#print axioms D2.P07.step_minComplete
#print axioms D2.P07.reach_not_minComplete
