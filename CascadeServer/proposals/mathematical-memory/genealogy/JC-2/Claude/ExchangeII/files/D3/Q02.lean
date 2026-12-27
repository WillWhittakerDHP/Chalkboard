import CascadeMemory.Support.Resolution.ObstructionCatalogue
set_option autoImplicit false
namespace D3.Q02
open _root_.Inquiry.Resolution Cascade.Support Cascade.Inquiry.Issues.MentionSome Cascade.Inquiry.RestrictionFutures
open Cascade.Support.Resolution.ObstructionCatalogue
variable {M A P : Type}

/-- Excluding the finite obstructions = every finite admitted family has a common response. -/
theorem finite_obsExcludes_iff (R : M → A → Prop) (base : Set M) (prem : P → M → Prop) (S : Set P) :
    Excludes {O ∈ Obs (mentionSome R) base | O.Finite} (obsPrem prem) (fun _ => ()) Set.univ S ↔
      ∀ T ⊆ fam base prem S, T.Finite → T ∈ mentionSome R := by
  constructor
  · intro h T hT hf
    by_contra hn
    obtain ⟨O, hO, hob⟩ := obsComplete_of_finite (mentionSome R) hf T subset_rfl hn
    exact h O ⟨⟨⟨fun m hm => (hT (hO hm)).1, hob⟩, hf.subset hO⟩, fun p hp m hm => (hT (hO hm)).2 p hp⟩ trivial
  · rintro h O ⟨⟨⟨hb, hob⟩, hf⟩, hp⟩ -
    exact hob.1 (h O (fun m hm => ⟨hb hm, fun p hpS => hp p hpS m hm⟩) hf)

/-- Situations and responses `x n`, `a n` with `a n` acceptable at `x 0, …, x n` and not at `x (n+1)`. -/
def Ladder (R : M → A → Prop) : Prop :=
  ∃ (x : ℕ → M) (a : ℕ → A), ∀ n, (∀ i ≤ n, R (x i) (a n)) ∧ ¬ R (x (n + 1)) (a n)

theorem ladder_of_bad {R : M → A → Prop} {Γ : Set M} (hf : ∀ T ⊆ Γ, T.Finite → T ∈ mentionSome R)
    (hΓ : Γ ∉ mentionSome R) : Ladder R := by
  classical
  have h1 (T : {T : Finset M // ↑T ⊆ Γ}) : ∃ a, ∀ m ∈ T.1, R m a := hf _ T.2 T.1.finite_toSet
  choose c hc using h1
  have h2 (T : {T : Finset M // ↑T ⊆ Γ}) : ∃ w ∈ Γ, ¬ R w (c T) := by
    by_contra! h; exact hΓ ⟨_, h⟩
  choose w hw hwc using h2
  let F : ℕ → {T : Finset M // ↑T ⊆ Γ} := fun n => Nat.rec ⟨∅, by simp⟩
    (fun _ T => ⟨insert (w T) T.1, by
      rw [Finset.coe_insert]; exact Set.insert_subset (hw T) T.2⟩) n
  have hs (n : ℕ) : (F (n + 1)).1 = insert (w (F n)) (F n).1 := rfl
  have hm : Monotone fun n => (F n).1 := monotone_nat_of_le_succ fun n => by
    simp only [hs]; exact Finset.subset_insert _ _
  refine ⟨fun n => w (F n), fun n => c (F (n + 1)), fun n => ⟨fun i hi => hc _ _ ?_, hwc _⟩⟩
  exact hm (Nat.succ_le_succ hi) (by simp only [Nat.succ_eq_add_one, hs]; exact Finset.mem_insert_self _ _)

/-- The finite obstructions decide resolution for every choice of background, premises and permitted responses iff
the demand has no ladder. -/
theorem finite_obstructions_decide_iff (R : M → A → Prop) :
    (∀ (B : Set A) (base : Set M) (P : Type) (prem : P → M → Prop) (S : Set P),
      Excludes {O ∈ Obs (mentionSome fun m (b : B) => R m b) base | O.Finite} (obsPrem prem) (fun _ => ()) Set.univ S ↔
        fam base prem S ∈ mentionSome fun m (b : B) => R m b) ↔ ¬ Ladder R := by
  constructor
  · rintro h ⟨x, a, hxa⟩
    have := (h (Set.range a) (Set.range x) Empty (fun p => p.elim) ∅).1 ((finite_obsExcludes_iff _ _ _ _).2 ?_)
    · obtain ⟨⟨_, n, rfl⟩, hb⟩ := this
      exact (hxa n).2 (hb (x (n + 1)) ⟨⟨_, rfl⟩, by simp⟩)
    · intro T hT hf
      obtain ⟨I, hI, rfl⟩ : ∃ I : Set ℕ, I.Finite ∧ x '' I = T := by
        choose! g hg using fun m (hm : m ∈ T) => (hT hm).1
        exact ⟨g '' T, hf.image g, by
          rw [Set.image_image]; exact (Set.image_congr hg).trans (Set.image_id T)⟩
      obtain ⟨n, hn⟩ := hI.bddAbove
      exact ⟨⟨a n, n, rfl⟩, by rintro _ ⟨i, hi, rfl⟩; exact (hxa n).1 i (hn hi)⟩
  · intro hL B base P prem S
    rw [finite_obsExcludes_iff]
    constructor
    · intro h
      by_contra hn
      obtain ⟨x, a, hxa⟩ := ladder_of_bad h hn
      exact hL ⟨x, fun n => (a n).1, hxa⟩
    · rintro ⟨b, hb⟩ T hT -
      exact ⟨b, fun m hm => hb m (hT hm)⟩

/-- Then the full obstruction catalogue decides too. -/
theorem obsExcludes_iff_of_no_ladder {R : M → A → Prop} (h : ¬ Ladder R) (base : Set M) (prem : P → M → Prop)
    (S : Set P) : Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S ↔
      fam base prem S ∈ mentionSome R := by
  refine obsExcludes_iff R base prem (obsComplete_of_finitary (fun Γ hΓ => ?_) base) S
  by_contra! hf
  exact h (ladder_of_bad hf hΓ)

/-- No ladder when there are finitely many responses, whatever the situations. -/
theorem not_ladder_of_finite [Finite A] (R : M → A → Prop) : ¬ Ladder R := by
  rintro ⟨x, a, h⟩
  refine not_injective_infinite_finite a fun m n e => ?_
  by_contra hne
  obtain hmn | hmn := Nat.lt_or_gt_of_ne hne
  · exact (h m).2 (e ▸ (h n).1 (m + 1) hmn)
  · exact (h n).2 (e ▸ (h m).1 (n + 1) hmn)

/-- The converse of `obsExcludes_iff`: completeness is needed if the catalogue is to decide for all premises. -/
theorem obsComplete_iff_decides (R : M → A → Prop) (base : Set M) : ObsComplete (mentionSome R) base ↔
    ∀ (P : Type) (prem : P → M → Prop) (S : Set P),
      Excludes (Obs (mentionSome R) base) (obsPrem prem) (fun _ => ()) Set.univ S → fam base prem S ∈ mentionSome R := by
  refine ⟨fun hc P prem S => (obsExcludes_iff R base prem hc S).1, fun h Γ hΓ hn => ?_⟩
  by_contra! hO
  have hfam : fam base (fun (_ : Unit) m => m ∈ Γ) Set.univ = Γ := by
    ext m; exact ⟨fun h => h.2 () trivial, fun h => ⟨hΓ h, fun _ _ => h⟩⟩
  refine hn (hfam ▸ h Unit (fun _ m => m ∈ Γ) Set.univ ((obsExcludes_iff_hits ..).2 fun O _ hob => ?_))
  by_contra! hm
  exact hO O (fun m hmO => hm m hmO () trivial) hob
#print axioms finite_obstructions_decide_iff
#print axioms obsExcludes_iff_of_no_ladder
#print axioms not_ladder_of_finite
#print axioms obsComplete_iff_decides
end D3.Q02
