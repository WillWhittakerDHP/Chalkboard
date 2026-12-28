import Mathlib
set_option autoImplicit false
namespace F1
open Set
variable {Ω τ α : Type*} (T : Ω → τ) (q : Ω → α)

def Arises (F : Set Ω) (t : τ) : Prop := ∃ x ∈ F, T x = t
def FixedAt (F : Set Ω) (t : τ) : Prop := ∀ x ∈ F, ∀ y ∈ F, T x = t → T y = t → q x = q y
def Vouches (G H : Set Ω) (t : τ) : Prop := ∀ x ∈ G, T x = t → x ∈ H
def Against (H : Set Ω) (t : τ) : Prop := ¬ Arises T H t
def Meets (F U : Set Ω) : Prop := ∃ x ∈ F, x ∈ U
def TellsApart (S : Set (Set Ω)) (F F' : Set Ω) : Prop := ∃ U ∈ S, ¬ (Meets F U ↔ Meets F' U)
/-- the tests that look only at the record -/
def recordTests : Set (Set Ω) := {U | ∃ V : Set τ, U = T ⁻¹' V}
variable {T q}

theorem not_tells_sub {S : Set (Set Ω)} {G H : Set Ω} (h : H ⊆ G) :
    ¬ TellsApart S G H ↔ ∀ U ∈ S, Meets G U → Meets H U := by
  unfold TellsApart; push Not
  exact forall₂_congr fun U _ => ⟨fun k => k.1, fun k => ⟨k, fun ⟨x, hx, hu⟩ => ⟨x, h hx, hu⟩⟩⟩

/-- MAIN 1. The collections that notice every assumption making `q` fixed at all records. -/
theorem notices_iff [Nonempty α] (S : Set (Set Ω)) (G : Set Ω) :
    (∀ H ⊆ G, (∀ t, FixedAt T q H t) → TellsApart S G H) ↔
      ∀ f : τ → α, ∃ U ∈ S, Meets G U ∧ ∀ x ∈ G, x ∈ U → q x ≠ f (T x) := by
  classical
  constructor
  · intro h f
    have := h {x ∈ G | q x = f (T x)} (fun x hx => hx.1)
      (fun t x hx y hy e e' => by rw [hx.2, hy.2, e, e'])
    by_contra k; push Not at k
    refine (not_tells_sub (sep_subset _ _)).2 (fun U hU m => ?_) this
    obtain ⟨x, hx, hu, e⟩ := k U hU m
    exact ⟨x, ⟨hx, e⟩, hu⟩
  · intro h H hH hf
    by_contra k
    rw [not_tells_sub hH] at k
    obtain ⟨U, hU, m, hne⟩ := h fun t => if c : ∃ x ∈ H, T x = t then q c.choose else Classical.arbitrary α
    obtain ⟨x, hx, hu⟩ := k U hU m
    refine hne x (hH hx) hu ?_
    have c : ∃ y ∈ H, T y = T x := ⟨x, hx, rfl⟩
    simp only [dite_eq_left c]
    exact hf (T x) x hx _ c.choose_spec.1 rfl c.choose_spec.2

/-- MAIN 2. Tests on the record never do: some assumption keeps all records and fixes `q` at each. -/
theorem records_blind (G : Set Ω) (q : Ω → α) :
    ∃ H ⊆ G, (∀ t, FixedAt T q H t) ∧ (∀ t, Arises T H t ↔ Arises T G t) ∧ ¬ TellsApart (recordTests T) G H := by
  classical
  let H : Set Ω := {x | ∃ c : ∃ y ∈ G, T y = T x, x = c.choose}
  have sub : H ⊆ G := by rintro x ⟨c, e⟩; rw [e]; exact c.choose_spec.1
  have ar : ∀ x ∈ G, ∃ y ∈ H, T y = T x := fun x hx => by
    have c : ∃ y ∈ G, T y = T x := ⟨x, hx, rfl⟩
    refine ⟨c.choose, ⟨⟨c.choose, c.choose_spec.1, rfl⟩, ?_⟩, c.choose_spec.2⟩
    congr 1; funext y; rw [c.choose_spec.2]
  refine ⟨H, sub, ?_, fun t => ⟨fun ⟨x, h, e⟩ => ⟨x, sub h, e⟩, fun ⟨x, h, e⟩ => ?_⟩, ?_⟩
  · rintro t x ⟨c, e⟩ y ⟨c', e'⟩ h h'
    have : x = y := by rw [e, e']; congr 1; funext z; rw [h, h']
    rw [this]
  · obtain ⟨y, hy, k⟩ := ar x h; exact ⟨y, hy, k.trans e⟩
  · rw [not_tells_sub sub]
    rintro U ⟨V, rfl⟩ ⟨x, hx, hu⟩
    obtain ⟨y, hy, k⟩ := ar x hx
    exact ⟨y, hy, by simpa [k] using hu⟩

/-- MAIN 3a. One test is never enough. -/
theorem one_test_fails [Nonempty α] (U : Set Ω) (G : Set Ω) :
    ∃ H ⊆ G, (∀ t, FixedAt T q H t) ∧ ¬ TellsApart {U} G H := by
  by_contra k; push Not at k
  have := (notices_iff (T := T) (q := q) {U} G).1 k
  by_cases m : Meets G U
  · obtain ⟨x, hx, hu⟩ := m
    obtain ⟨V, hV, -, h⟩ := this fun _ => q x
    obtain rfl : V = U := hV
    exact h x hx hu rfl
  · obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨V, hV, h, -⟩ := this fun _ => a
    obtain rfl : V = U := hV
    exact m h

/-- MAIN 3b. Two tests notice every such assumption iff, within `G`, all their courses share one record and
no value occurs in both. -/
theorem two_tests_iff [Nonempty α] (U V G : Set Ω) :
    (∀ H ⊆ G, (∀ t, FixedAt T q H t) → TellsApart {U, V} G H) ↔
      Meets G U ∧ Meets G V ∧ ∀ x ∈ G, x ∈ U → ∀ y ∈ G, y ∈ V → T x = T y ∧ q x ≠ q y := by
  classical
  rw [notices_iff]
  constructor
  · intro h
    have mU : Meets G U := by
      by_contra m
      by_cases mv : Meets G V
      · obtain ⟨y, hy, hv⟩ := mv
        obtain ⟨W, rfl | rfl, k, l⟩ := h fun _ => q y
        exacts [m k, l y hy hv rfl]
      · obtain ⟨a⟩ := ‹Nonempty α›
        obtain ⟨W, rfl | rfl, k, l⟩ := h fun _ => a
        exacts [m k, mv k]
    have mV : Meets G V := by
      by_contra m
      obtain ⟨y, hy, hv⟩ := mU
      obtain ⟨W, rfl | rfl, k, l⟩ := h fun _ => q y
      exacts [l y hy hv rfl, m k]
    refine ⟨mU, mV, fun x hx hu y hy hv => ?_⟩
    by_contra c
    obtain ⟨W, rfl | rfl, k, l⟩ := h fun t => if t = T x then q x else q y
    · exact l x hx hu (by simp)
    · refine l y hy hv ?_
      by_cases e : T y = T x
      · simp only [e, ite_true]; by_contra ne; exact c ⟨e.symm, fun z => ne z.symm⟩
      · simp [e]
  · rintro ⟨⟨x, hx, hu⟩, ⟨y, hy, hv⟩, h⟩ f
    by_cases e : ∃ x' ∈ G, x' ∈ U ∧ q x' = f (T x')
    · obtain ⟨x', hx', hu', e⟩ := e
      refine ⟨V, Or.inr rfl, ⟨y, hy, hv⟩, fun z hz hzv k => ?_⟩
      have := h x' hx' hu' z hz hzv
      exact this.2 (by rw [e, k, this.1])
    · push Not at e
      exact ⟨U, Or.inl rfl, ⟨x, hx, hu⟩, fun z hz hzu => e z hz hzu⟩

/-- Some collection notices all of them iff `q` is not already fixed at every record of `G`; two tests then do. -/
theorem noticeable_iff [Nonempty α] (G : Set Ω) :
    (∃ U V : Set Ω, ∀ H ⊆ G, (∀ t, FixedAt T q H t) → TellsApart {U, V} G H) ↔ ¬ ∀ t, FixedAt T q G t := by
  constructor
  · rintro ⟨U, V, h⟩ k
    obtain ⟨W, -, c⟩ := h G subset_rfl k
    exact c Iff.rfl
  · intro h; unfold FixedAt at h; push Not at h
    obtain ⟨t, x, hx, y, hy, e, e', ne⟩ := h
    refine ⟨{x}, {y}, (two_tests_iff _ _ _).2 ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ?_⟩⟩
    rintro _ _ rfl _ _ rfl; exact ⟨e.trans e'.symm, ne⟩

/-- MAIN 4. The assumption is idle at `t` for every question. -/
theorem idle_iff [Nontrivial α] {G H : Set Ω} (t : τ) :
    (∀ q : Ω → α, FixedAt T q H t → FixedAt T q G t) ↔
      Vouches T G H t ∨ {x ∈ G | T x = t}.Subsingleton := by
  classical
  obtain ⟨a, b, ab⟩ := exists_pair_ne α
  constructor
  · intro h
    by_contra c; push Not at c
    obtain ⟨c1, c2⟩ := c
    unfold Vouches at c1; push Not at c1
    obtain ⟨x, hx, e, hn⟩ := c1
    obtain ⟨y, hy, z, hz, ne⟩ := c2
    have : ∃ w ∈ G, T w = t ∧ w ≠ x := by
      by_cases k : y = x
      · exact ⟨z, hz.1, hz.2, fun l => ne (k.trans l.symm)⟩
      · exact ⟨y, hy.1, hy.2, k⟩
    obtain ⟨w, hw, ew, nw⟩ := this
    have := h (fun u => if u = x then a else b)
      (fun u hu v hv _ _ => by
        have h1 : u ≠ x := fun l => hn (l ▸ hu)
        have h2 : v ≠ x := fun l => hn (l ▸ hv)
        simp [h1, h2]) x hx w hw e ew
    simp [nw] at this; exact ab this
  · rintro (h | h) q k x hx y hy e e'
    · exact k x (h x hx e) y (h y hy e') e e'
    · rw [h ⟨hx, e⟩ ⟨hy, e'⟩]

/-- The records of `G` all vouch or speak against iff no kept and dropped course share a record. -/
theorem all_speak_iff {G H : Set Ω} :
    (∀ t, Arises T G t → Vouches T G H t ∨ Against T H t) ↔ ∀ x ∈ H, ∀ y ∈ G \ H, T x ≠ T y := by
  constructor
  · intro h x hx y hy e
    rcases h (T y) ⟨y, hy.1, rfl⟩ with k | k
    · exact hy.2 (k y hy.1 rfl)
    · exact k ⟨x, hx, e⟩
  · rintro h t -
    by_contra c; push Not at c
    obtain ⟨c1, c2⟩ := c
    unfold Vouches at c1; push Not at c1
    obtain ⟨y, hy, e, hn⟩ := c1
    obtain ⟨x, hx, e'⟩ := not_not.1 c2
    exact h x hx y ⟨hy, hn⟩ (e'.trans e.symm)

/-! ### Putting courses back -/
/-- the courses whose return no test in `S` can notice -/
def reach (S : Set (Set Ω)) (H : Set Ω) : Set Ω := {x | ∀ U ∈ S, x ∈ U → Meets H U}

theorem unnoticed_iff (S : Set (Set Ω)) (H K : Set Ω) :
    ¬ TellsApart S (H ∪ K) H ↔ K ⊆ reach S H := by
  rw [not_tells_sub subset_union_left]
  constructor
  · exact fun h x hx U hU hu => h U hU ⟨x, Or.inr hx, hu⟩
  · rintro h U hU ⟨x, hx | hx, hu⟩
    exacts [⟨x, hx, hu⟩, h hx U hU hu]

theorem same_reach_iff (S : Set (Set Ω)) (F F' : Set Ω) :
    ¬ TellsApart S F F' ↔ reach S F = reach S F' := by
  constructor
  · intro h; unfold TellsApart at h; push Not at h
    exact Set.ext fun x => forall₂_congr fun U hU => imp_congr_right fun _ => h U hU
  · rintro h ⟨U, hU, c⟩
    refine c ⟨fun ⟨x, hx, hu⟩ => ?_, fun ⟨x, hx, hu⟩ => ?_⟩
    · have : x ∈ reach S F := fun V _ hv => ⟨x, hx, hv⟩
      exact (h ▸ this) U hU hu
    · have : x ∈ reach S F' := fun V _ hv => ⟨x, hx, hv⟩
      exact (h ▸ this) U hU hu

theorem reach_records (H : Set Ω) : reach (recordTests T) H = {x | Arises T H (T x)} := by
  ext x; constructor
  · intro h; obtain ⟨y, hy, e⟩ := h (T ⁻¹' {T x}) ⟨_, rfl⟩ rfl; exact ⟨y, hy, e⟩
  · rintro ⟨y, hy, e⟩ _ ⟨V, rfl⟩ hu; exact ⟨y, hy, by simpa [e] using hu⟩

/-- MAIN 5. `q` stays fixed under every unnoticed return iff it is fixed on the largest one. -/
theorem survives_iff (S : Set (Set Ω)) {G H : Set Ω} (hH : H ⊆ G) (t : τ) :
    (∀ K ⊆ G, ¬ TellsApart S (H ∪ K) H → FixedAt T q (H ∪ K) t) ↔ FixedAt T q (reach S H ∩ G) t := by
  have hr : H ⊆ reach S H := fun x hx U _ hu => ⟨x, hx, hu⟩
  constructor
  · intro h x hx y hy
    exact h (reach S H ∩ G) inter_subset_right ((unnoticed_iff _ _ _).2 inter_subset_left)
      x (Or.inr hx) y (Or.inr hy)
  · intro h K hK k x hx y hy
    have := (unnoticed_iff _ _ _).1 k
    exact h x (hx.elim (fun z => ⟨hr z, hH z⟩) fun z => ⟨this z, hK z⟩)
      y (hy.elim (fun z => ⟨hr z, hH z⟩) fun z => ⟨this z, hK z⟩)

/-- for record tests, survival says the assumption was not needed at records that arise in `H` -/
theorem survives_records {G H : Set Ω} (hH : H ⊆ G) (t : τ) :
    (∀ K ⊆ G, ¬ TellsApart (recordTests T) (H ∪ K) H → FixedAt T q (H ∪ K) t) ↔
      (Arises T H t → FixedAt T q G t) := by
  rw [survives_iff _ hH, reach_records]
  constructor
  · intro h ⟨z, hz, e⟩ x hx y hy ex ey
    exact h x ⟨⟨z, hz, e.trans ex.symm⟩, hx⟩ y ⟨⟨z, hz, e.trans ey.symm⟩, hy⟩ ex ey
  · intro h x hx y hy ex ey
    exact h (ex ▸ hx.1) x hx.2 y hy.2 ex ey

theorem fixed_union_iff (F K : Set Ω) (t : τ) : FixedAt T q (F ∪ K) t ↔
    FixedAt T q F t ∧ FixedAt T q K t ∧ ∀ x ∈ F, ∀ y ∈ K, T x = t → T y = t → q x = q y := by
  constructor
  · exact fun h => ⟨fun x hx y hy => h x (.inl hx) y (.inl hy), fun x hx y hy => h x (.inr hx) y (.inr hy),
      fun x hx y hy => h x (.inl hx) y (.inr hy)⟩
  · rintro ⟨h1, h2, h3⟩ x (hx | hx) y (hy | hy) e e'
    exacts [h1 x hx y hy e e', h3 x hx y hy e e', (h3 y hy x hx e' e).symm, h2 x hx y hy e e']

/-- MAIN 6. A largest return that keeps `q` fixed at every record exists iff `q` is fixed in `G` at every record that
does not arise in `H`. -/
theorem largest_iff {G H : Set Ω} (hH : H ⊆ G) (hf : ∀ t, FixedAt T q H t) :
    (∃ F, IsGreatest {F | H ⊆ F ∧ F ⊆ G ∧ ∀ t, FixedAt T q F t} F) ↔
      ∀ t, Against T H t → FixedAt T q G t := by
  constructor
  · rintro ⟨F, ⟨-, -, h3⟩, hg⟩ t ha x hx y hy e e'
    have key : ∀ z ∈ G, T z = t → z ∈ F := fun z hz ez => by
      refine hg (a := H ∪ {z}) ⟨subset_union_left, union_subset hH (singleton_subset_iff.2 hz), fun s => ?_⟩ (Or.inr rfl)
      refine (fixed_union_iff _ _ _).2 ⟨hf s, by rintro _ rfl _ rfl _ _; rfl, ?_⟩
      rintro u hu _ rfl eu ev
      exact absurd ⟨u, hu, eu.trans (ev.symm.trans ez)⟩ ha
    exact h3 t x (key x hx e) y (key y hy e') e e'
  · intro h
    refine ⟨{x ∈ G | ∀ y ∈ H, T y = T x → q y = q x}, ⟨fun x hx => ⟨hH hx, fun y hy e => hf _ y hy x hx e rfl⟩,
      fun x hx => hx.1, fun t x hx y hy e e' => ?_⟩, fun F ⟨h1, h2, h3⟩ x hx =>
        ⟨h2 hx, fun y hy e => h3 _ y (h1 hy) x hx e rfl⟩⟩
    by_cases a : Arises T H t
    · obtain ⟨z, hz, ez⟩ := a
      exact (hx.2 z hz (ez.trans e.symm)).symm.trans (hy.2 z hz (ez.trans e'.symm))
    · exact h t a x hx.1 y hy.1 e e'

/-! ### Several assumptions -/
/-- Unnoticed steps compose. -/
theorem unnoticed_trans {S : Set (Set Ω)} {A B C : Set Ω} (h : ¬ TellsApart S A B) (k : ¬ TellsApart S B C) :
    ¬ TellsApart S A C := by rw [same_reach_iff] at *; exact h.trans k

/-- Two assumptions, each unnoticed by the record, can leave nothing together: two courses, one record. -/
theorem jointly_noticed : let T : Bool → Unit := fun _ => ()
    ¬ TellsApart (recordTests T) univ {true} ∧ ¬ TellsApart (recordTests T) univ {false} ∧
      TellsApart (recordTests T) univ ({true} ∩ {false}) := by
  intro T
  have a : ∀ b : Bool, ¬ TellsApart (recordTests T) univ {b} := fun b => by
    rw [not_tells_sub (subset_univ _)]; rintro _ ⟨V, rfl⟩ ⟨x, -, hx⟩; exact ⟨b, rfl, hx⟩
  refine ⟨a _, a _, T ⁻¹' univ, ⟨_, rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx, -⟩ := h.1 ⟨true, trivial, trivial⟩
  exact absurd (hx.1.symm.trans hx.2) (by decide)

/-! ### Differences -/
section Diff
variable {δ : Type*}
def back (δ : Type*) : Set (Set δ × Set δ) := {c | c.2 ⊆ c.1}
def keep (B : Set δ) : Set (Set δ × Set δ) := {c ∈ back δ | c.1 ⊆ B}

theorem diff_against (B E : Set δ) : Against Prod.snd (keep B) E ↔ ¬ E ⊆ B := by
  refine not_congr ⟨?_, fun h => ⟨(E, E), ⟨subset_refl E, h⟩, rfl⟩⟩
  rintro ⟨⟨D, _⟩, ⟨h, k⟩, rfl⟩; exact h.trans k
/-- MAIN 7. No record vouches for any assumption but the empty one. -/
theorem diff_vouches (B E : Set δ) : Vouches Prod.snd (back δ) (keep B) E ↔ B = univ := by
  constructor
  · exact fun h => univ_subset_iff.1 (h (univ, E) (subset_univ E) rfl).2
  · rintro rfl x hx _; exact ⟨hx, subset_univ _⟩

/-- What is fixed is what is constant between what was found and what is allowed. -/
theorem diff_fixed {α : Type*} (g : Set δ → α) (B E : Set δ) :
    FixedAt Prod.snd (fun c => g c.1) (keep B) E ↔ (E ⊆ B → ∀ D, E ⊆ D → D ⊆ B → g D = g B) := by
  constructor
  · intro h k D h1 h2; exact h (D, E) ⟨h1, h2⟩ (B, E) ⟨k, subset_rfl⟩ rfl rfl
  · rintro h ⟨D, _⟩ ⟨h1, h2⟩ ⟨D', _⟩ ⟨h1', h2'⟩ rfl e
    obtain rfl : _ = _ := e
    exact (h (h1.trans h2) D h1 h2).trans (h (h1.trans h2) D' h1' h2').symm

theorem diff_fixed_mono {α : Type*} [PartialOrder α] {g : Set δ → α} (hg : Monotone g) {B E : Set δ} (k : E ⊆ B) :
    FixedAt Prod.snd (fun c => g c.1) (keep B) E ↔ g E = g B := by
  rw [diff_fixed]
  exact ⟨fun h => h k E subset_rfl k, fun h _ D h1 h2 => le_antisymm (hg h2) (h ▸ hg h1)⟩

/-- "There is no difference" is fixed at the empty record iff no difference was allowed at the start. -/
theorem none_found (B : Set δ) : FixedAt Prod.snd (fun c => c.1 = ∅) (keep B) ∅ ↔ B = ∅ := by
  rw [diff_fixed (fun D => D = ∅)]
  exact ⟨fun h => (h (empty_subset _) ∅ subset_rfl (empty_subset _)).mp rfl, by
    rintro rfl _ D - h; exact congrArg (· = ∅) (subset_empty_iff.1 h)⟩

/-- Allowing `B` or `C` and allowing `B ∪ C` leave the same records iff one contains the other. -/
theorem diff_union (B C : Set δ) :
    ¬ TellsApart (recordTests Prod.snd) (keep (B ∪ C)) (keep B ∪ keep C) ↔ B ⊆ C ∨ C ⊆ B := by
  have s : keep B ∪ keep C ⊆ keep (B ∪ C) := by
    rintro x (hx | hx)
    exacts [⟨hx.1, hx.2.trans subset_union_left⟩, ⟨hx.1, hx.2.trans subset_union_right⟩]
  rw [not_tells_sub s]
  constructor
  · intro h
    obtain ⟨⟨D, E⟩, hx, e⟩ := h (Prod.snd ⁻¹' {B ∪ C}) ⟨_, rfl⟩ ⟨(B ∪ C, B ∪ C), ⟨subset_refl (B ∪ C), subset_refl (B ∪ C)⟩, rfl⟩
    obtain rfl : E = B ∪ C := e
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr (subset_union_right.trans (h1.trans h2))
    · exact .inl (subset_union_left.trans (h1.trans h2))
  · rintro (h | h) U _ ⟨x, hx, hu⟩
    · exact ⟨x, .inr ⟨hx.1, by simpa [union_eq_self_of_subset_left h] using hx.2⟩, hu⟩
    · exact ⟨x, .inl ⟨hx.1, by simpa [union_eq_self_of_subset_right h] using hx.2⟩, hu⟩
end Diff
end F1
open F1
#print axioms notices_iff
#print axioms records_blind
#print axioms one_test_fails
#print axioms two_tests_iff
#print axioms noticeable_iff
#print axioms idle_iff
#print axioms all_speak_iff
#print axioms unnoticed_iff
#print axioms same_reach_iff
#print axioms survives_iff
#print axioms survives_records
#print axioms largest_iff
#print axioms unnoticed_trans
#print axioms jointly_noticed
#print axioms diff_against
#print axioms diff_vouches
#print axioms diff_fixed
#print axioms diff_fixed_mono
#print axioms none_found
#print axioms diff_union
