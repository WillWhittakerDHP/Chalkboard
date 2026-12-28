import Mathlib
open Set
namespace F1
variable {Ω τ α : Type*}

def Arises (T : Ω → τ) (F : Set Ω) (t : τ) : Prop := ∃ x ∈ F, T x = t
def Fixed (T : Ω → τ) (q : Ω → α) (F : Set Ω) (t : τ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, T x = t → T y = t → q x = q y
def Vouches (T : Ω → τ) (G H : Set Ω) (t : τ) : Prop := ∀ x ∈ G, T x = t → x ∈ H
def Against (T : Ω → τ) (H : Set Ω) (t : τ) : Prop := ¬ Arises T H t
def Meets (F U : Set Ω) : Prop := ∃ x ∈ F, x ∈ U
def TellsApart (S : Set (Set Ω)) (F F' : Set Ω) : Prop := ∃ U ∈ S, ¬ (Meets F U ↔ Meets F' U)
def recordTests (T : Ω → τ) : Set (Set Ω) := {U | ∃ V : Set τ, U = T ⁻¹' V}
/-- courses all of whose tests are already met by `H` -/
def Hidden (S : Set (Set Ω)) (H : Set Ω) : Set Ω := {x | ∀ U ∈ S, x ∈ U → Meets H U}

/-- Dropping the assumption is safe for all questions. -/
theorem transfer_iff [Nontrivial α] (T : Ω → τ) (G H : Set Ω) (t : τ) :
    (∀ q : Ω → α, Fixed T q H t → Fixed T q G t) ↔
      Vouches T G H t ∨ ∀ x ∈ G, ∀ y ∈ G, T x = t → T y = t → x = y := by
  classical
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hv, x, hx, y, hy, tx, ty, hxy⟩ := hc
    unfold Vouches at hv
    push Not at hv
    obtain ⟨g, hg, tg, gH⟩ := hv
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have key := h (fun z => if z = g then a else b) (by
      intro u hu v hv _ _
      have h1 : u ≠ g := fun e => gH (e ▸ hu)
      have h2 : v ≠ g := fun e => gH (e ▸ hv)
      simp [h1, h2])
    by_cases e : x = g
    · have := key g hg y hy tg ty
      have h2 : y ≠ g := fun e' => hxy (e.trans e'.symm)
      simp [h2, hab] at this
    · have := key g hg x hx tg tx
      simp [e, hab] at this
  · rintro (h | h) q hq x hx y hy tx ty
    · exact hq x (h x hx tx) y (h y hy ty) tx ty
    · rw [h x hx y hy tx ty]

theorem fixed_union_iff (T : Ω → τ) (q : Ω → α) (H K : Set Ω) (t : τ) :
    Fixed T q (H ∪ K) t ↔ Fixed T q H t ∧ Fixed T q K t ∧
      ∀ x ∈ H, ∀ y ∈ K, T x = t → T y = t → q x = q y := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x (.inl hx) y (.inl hy), fun x hx y hy => h x (.inr hx) y (.inr hy),
      fun x hx y hy => h x (.inl hx) y (.inr hy)⟩
  · rintro ⟨h1, h2, h3⟩ x (hx | hx) y (hy | hy) tx ty
    · exact h1 x hx y hy tx ty
    · exact h3 x hx y hy tx ty
    · exact (h3 y hy x hx ty tx).symm
    · exact h2 x hx y hy tx ty

/-- Two assumptions sharing a course with record `t`. -/
theorem fixed_union_of_common (T : Ω → τ) (q : Ω → α) {H K : Set Ω} {t : τ}
    (hH : Fixed T q H t) (hK : Fixed T q K t) (hc : Arises T (H ∩ K) t) :
    Fixed T q (H ∪ K) t := by
  obtain ⟨z, ⟨z1, z2⟩, tz⟩ := hc
  exact (fixed_union_iff T q H K t).2 ⟨hH, hK, fun x hx y hy tx ty =>
    (hH x hx z z1 tx tz).trans (hK z z2 y hy tz ty)⟩

/-- the candidate for the largest harmless return -/
def Largest (T : Ω → τ) (q : Ω → α) (G H : Set Ω) : Set Ω :=
  {g | g ∈ G ∧ ∀ h ∈ H, T h = T g → q h = q g}

theorem greatest_iff (T : Ω → τ) (q : Ω → α) {G H : Set Ω} (hq : ∀ t, Fixed T q H t) :
    (∃ K, IsGreatest {K | K ⊆ G ∧ ∀ t, Fixed T q (H ∪ K) t} K) ↔
      ∀ t, Against T H t → Fixed T q G t := by
  constructor
  · rintro ⟨K, ⟨_, hK⟩, hub⟩ t ht
    have sing : ∀ g ∈ G, T g = t → g ∈ K := by
      intro g hg tg
      refine hub (a := {g}) ⟨by simpa using hg, fun s => ?_⟩ rfl
      rw [fixed_union_iff]
      refine ⟨hq s, ?_, ?_⟩
      · rintro x rfl y rfl _ _; rfl
      · rintro x hx y rfl tx ty
        exact absurd ⟨x, hx, tx.trans (ty.symm.trans tg)⟩ ht
    intro x hx y hy tx ty
    exact hK t x (.inr (sing x hx tx)) y (.inr (sing y hy ty)) tx ty
  · intro h
    refine ⟨Largest T q G H, ⟨fun g hg => hg.1, fun t => ?_⟩, ?_⟩
    · rw [fixed_union_iff]
      refine ⟨hq t, ?_, fun x hx y hy tx ty => hy.2 x hx (tx.trans ty.symm)⟩
      intro x hx y hy tx ty
      by_cases ha : Arises T H t
      · obtain ⟨z, hz, tz⟩ := ha
        exact (hx.2 z hz (tz.trans tx.symm)).symm.trans (hy.2 z hz (tz.trans ty.symm))
      · exact h t ha x hx.1 y hy.1 tx ty
    · rintro K ⟨hKG, hK⟩ g hg
      exact ⟨hKG hg, fun x hx e => hK (T g) x (.inl hx) g (.inr hg) e rfl⟩

/-- when it exists, the largest harmless return is `Largest` -/
theorem greatest_eq (T : Ω → τ) (q : Ω → α) {G H : Set Ω} (hq : ∀ t, Fixed T q H t)
    (h : ∀ t, Against T H t → Fixed T q G t) :
    IsGreatest {K | K ⊆ G ∧ ∀ t, Fixed T q (H ∪ K) t} (Largest T q G H) := by
  obtain ⟨K, hK⟩ := (greatest_iff T q hq).2 h
  have : K = Largest T q G H := by
    apply Subset.antisymm
    · intro g hg
      exact ⟨hK.1.1 hg, fun x hx e => hK.1.2 (T g) x (.inl hx) g (.inr hg) e rfl⟩
    · refine hK.2 ⟨fun g hg => hg.1, fun t => ?_⟩
      rw [fixed_union_iff]
      refine ⟨hq t, ?_, fun x hx y hy tx ty => hy.2 x hx (tx.trans ty.symm)⟩
      intro x hx y hy tx ty
      by_cases ha : Arises T H t
      · obtain ⟨z, hz, tz⟩ := ha
        exact (hx.2 z hz (tz.trans tx.symm)).symm.trans (hy.2 z hz (tz.trans ty.symm))
      · exact h t ha x hx.1 y hy.1 tx ty
  exact this ▸ hK

/-- exactly the returns inside `Hidden S H` go unnoticed -/
theorem unnoticed_iff (S : Set (Set Ω)) (H K : Set Ω) :
    ¬ TellsApart S H (H ∪ K) ↔ K ⊆ Hidden S H := by
  constructor
  · intro h x hx U hU xU
    by_contra hc
    exact h ⟨U, hU, fun e => hc (e.2 ⟨x, .inr hx, xU⟩)⟩
  · rintro h ⟨U, hU, hn⟩
    refine hn ⟨fun ⟨x, hx, xU⟩ => ⟨x, .inl hx, xU⟩, ?_⟩
    rintro ⟨x, hx | hx, xU⟩
    · exact ⟨x, hx, xU⟩
    · exact h hx U hU xU

theorem not_tellsApart_iff (S : Set (Set Ω)) (F F' : Set Ω) :
    ¬ TellsApart S F F' ↔ Hidden S F = Hidden S F' := by
  constructor
  · intro h
    unfold TellsApart at h
    push Not at h
    ext x
    exact forall₂_congr fun U hU => by rw [h U hU]
  · rintro h ⟨U, hU, hn⟩
    refine hn ⟨fun ⟨x, hx, xU⟩ => ?_, fun ⟨x, hx, xU⟩ => ?_⟩
    · have : x ∈ Hidden S F := fun V _ xV => ⟨x, hx, xV⟩
      exact (h ▸ this) U hU xU
    · have : x ∈ Hidden S F' := fun V _ xV => ⟨x, hx, xV⟩
      exact (h ▸ this) U hU xU

theorem harm_noticed_iff (S : Set (Set Ω)) (T : Ω → τ) (q : Ω → α) {G H : Set Ω} (hHG : H ⊆ G) :
    (∀ K ⊆ G, (∃ t, ¬ Fixed T q (H ∪ K) t) → TellsApart S H (H ∪ K)) ↔
      ∀ t, Fixed T q (G ∩ Hidden S H) t := by
  constructor
  · intro h t
    by_contra hc
    refine (unnoticed_iff S H (G ∩ Hidden S H)).2 inter_subset_right
      (h _ inter_subset_left ⟨t, fun hf => hc ?_⟩)
    exact fun x hx y hy => hf x (.inr hx) y (.inr hy)
  · rintro h K hK ⟨t, ht⟩
    by_contra hc
    have hs := (unnoticed_iff S H K).1 hc
    have hs' : H ∪ K ⊆ G ∩ Hidden S H := by
      rintro x (hx | hx)
      · exact ⟨hHG hx, fun U _ xU => ⟨x, hx, xU⟩⟩
      · exact ⟨hK hx, hs hx⟩
    exact ht fun x hx y hy => h t x (hs' hx) y (hs' hy)

theorem hidden_record (T : Ω → τ) (H : Set Ω) : Hidden (recordTests T) H = {x | Arises T H (T x)} := by
  ext x
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := h (T ⁻¹' {T x}) ⟨_, rfl⟩ rfl
    exact ⟨y, hy, e⟩
  · rintro ⟨y, hy, e⟩ U ⟨V, rfl⟩ xU
    exact ⟨y, hy, by simpa [e] using xU⟩

theorem harm_noticed_record_iff (T : Ω → τ) (q : Ω → α) {G H : Set Ω} (hHG : H ⊆ G) :
    (∀ K ⊆ G, (∃ t, ¬ Fixed T q (H ∪ K) t) → TellsApart (recordTests T) H (H ∪ K)) ↔
      ∀ t, Arises T H t → Fixed T q G t := by
  rw [harm_noticed_iff _ T q hHG, hidden_record]
  constructor
  · intro h t ht x hx y hy tx ty
    exact h t x ⟨hx, by simpa [tx] using ht⟩ y ⟨hy, by simpa [ty] using ht⟩ tx ty
  · intro h t x hx y hy tx ty
    exact h t (tx ▸ hx.2) x hx.1 y hy.1 tx ty

/-- every return at all is noticed from records iff each record of `H` vouches -/
theorem all_noticed_record_iff (T : Ω → τ) {G H : Set Ω} :
    (∀ K ⊆ G, ¬ K ⊆ H → TellsApart (recordTests T) H (H ∪ K)) ↔
      ∀ t, Arises T H t → Vouches T G H t := by
  constructor
  · intro h t ht x hx tx
    by_contra hc
    refine (unnoticed_iff (recordTests T) H {x}).2 ?_ (h {x} (by simpa using hx) (by simpa using hc))
    rw [hidden_record]
    rintro _ rfl
    simpa [tx] using ht
  · intro h K hK hn
    by_contra hc
    have := (unnoticed_iff _ H K).1 hc
    rw [hidden_record] at this
    exact hn fun x hx => h _ (this hx) x (hK hx) rfl

theorem vouches_inter_iff (T : Ω → τ) (G H H' : Set Ω) (t : τ) :
    Vouches T G (H ∩ H') t ↔ Vouches T G H t ∧ Vouches T G H' t :=
  ⟨fun h => ⟨fun x a b => (h x a b).1, fun x a b => (h x a b).2⟩,
   fun h x a b => ⟨h.1 x a b, h.2 x a b⟩⟩

theorem vouches_trans (T : Ω → τ) {G H J : Set Ω} {t : τ}
    (h : Vouches T G H t) (h' : Vouches T H J t) : Vouches T G J t :=
  fun x a b => h' x (h x a b) b

/-- a record may speak against two assumptions together and against neither alone -/
theorem against_inter_example : ∃ H H' : Set Bool,
    ¬ Against (fun _ => ()) H () ∧ ¬ Against (fun _ => ()) H' () ∧
      Against (fun _ => ()) (H ∩ H') () := by
  refine ⟨{true}, {false}, ?_, ?_, ?_⟩ <;> simp [Against, Arises]

section Instance
variable {δ : Type*}
abbrev Course (δ : Type*) := {p : Set δ × Set δ // p.2 ⊆ p.1}
def rec (c : Course δ) : Set δ := c.1.2
def real (c : Course δ) : Set δ := c.1.1
def Within (B : Set δ) : Set (Course δ) := {c | real c ⊆ B}

theorem inst_vouches_iff (B E : Set δ) : Vouches rec univ (Within B) E ↔ B = univ := by
  constructor
  · intro h
    exact univ_subset_iff.1 (h ⟨(univ, E), subset_univ _⟩ trivial rfl)
  · rintro rfl x _ _; exact subset_univ _

theorem inst_against_iff (B E : Set δ) : Against rec (Within B) E ↔ ¬ E ⊆ B := by
  unfold Against
  refine not_congr ⟨?_, fun h => ⟨⟨(E, E), subset_rfl⟩, h, rfl⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact x.2.trans hx

theorem inst_fixed_iff (f : Set δ → α) (B E : Set δ) :
    Fixed rec (fun c => f (real c)) (Within B) E ↔
      ∀ D, E ⊆ D → D ⊆ B → f D = f E := by
  constructor
  · intro h D h1 h2
    exact h ⟨(D, E), h1⟩ h2 ⟨(E, E), subset_rfl⟩ (h1.trans h2) rfl rfl
  · rintro h x hx y hy rfl ty
    have hy2 : rec x ⊆ real y := by rw [← ty]; exact y.2
    exact (h _ x.2 hx).trans (h _ hy2 hy).symm

/-- "there is no difference": settled without assumption exactly by a difference in the record -/
theorem inst_same_fixed_iff [Nonempty δ] (E : Set δ) :
    Fixed rec (fun c : Course δ => real c = ∅) univ E ↔ E.Nonempty := by
  have hu : (univ : Set (Course δ)) = Within univ := by ext; simp [Within]
  rw [hu, inst_fixed_iff (fun D => D = ∅)]
  constructor
  · intro h
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := h univ (empty_subset _) subset_rfl
    simp at this
  · intro h D h1 _
    simp [h.ne_empty, (h.mono h1).ne_empty]

/-- starting from "no differences", the largest harmless return is "no silent difference" -/
theorem inst_same_greatest :
    IsGreatest {K : Set (Course δ) | K ⊆ univ ∧
      ∀ t, Fixed rec (fun c => real c = ∅) (Within ∅ ∪ K) t}
      {c | rec c = ∅ → real c = ∅} := by
  have hL : Largest rec (fun c : Course δ => real c = ∅) univ (Within ∅)
      = {c | rec c = ∅ → real c = ∅} := by
    ext c
    constructor
    · intro h e
      have := h.2 ⟨(∅, ∅), subset_rfl⟩ (subset_rfl : (∅ : Set δ) ⊆ ∅) e.symm
      exact this.mp rfl
    · intro h
      refine ⟨trivial, fun x hx e => ?_⟩
      have hx0 : real x = ∅ := subset_empty_iff.1 hx
      have : rec x = ∅ := subset_empty_iff.1 (x.2.trans hx)
      simp [hx0, h (e ▸ this)]
  rw [← hL]
  apply greatest_eq
  · intro t x hx y hy _ _
    simp [subset_empty_iff.1 hx, subset_empty_iff.1 hy]
  · intro t ht x _ y _ tx ty
    rw [inst_against_iff, subset_empty_iff] at ht
    have h1 : real x ≠ ∅ := fun e => ht (subset_empty_iff.1 (tx ▸ e ▸ x.2))
    have h2 : real y ≠ ∅ := fun e => ht (subset_empty_iff.1 (ty ▸ e ▸ y.2))
    simp [h1, h2]
end Instance

#print axioms transfer_iff
#print axioms greatest_iff
#print axioms greatest_eq
#print axioms fixed_union_iff
#print axioms fixed_union_of_common
#print axioms unnoticed_iff
#print axioms not_tellsApart_iff
#print axioms harm_noticed_iff
#print axioms harm_noticed_record_iff
#print axioms all_noticed_record_iff
#print axioms vouches_inter_iff
#print axioms vouches_trans
#print axioms against_inter_example
#print axioms inst_vouches_iff
#print axioms inst_against_iff
#print axioms inst_fixed_iff
#print axioms inst_same_fixed_iff
#print axioms inst_same_greatest
end F1
