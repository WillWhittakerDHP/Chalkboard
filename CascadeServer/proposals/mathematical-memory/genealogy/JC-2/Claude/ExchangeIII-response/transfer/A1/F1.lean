import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Insert
open Set
namespace F1
variable {Ω τ α : Type*}

def Arises (T : Ω → τ) (F : Set Ω) (t : τ) : Prop := ∃ w ∈ F, T w = t
def Fixed (T : Ω → τ) (q : Ω → α) (F : Set Ω) (t : τ) : Prop :=
  ∀ w ∈ F, ∀ v ∈ F, T w = t → T v = t → q w = q v
def Vouches (T : Ω → τ) (G H : Set Ω) (t : τ) : Prop := ∀ w ∈ G, T w = t → w ∈ H
def Against (T : Ω → τ) (H : Set Ω) (t : τ) : Prop := ¬ Arises T H t
def Meets (F U : Set Ω) : Prop := ∃ w ∈ F, w ∈ U
def TellsApart (S : Set (Set Ω)) (F F' : Set Ω) : Prop := ∃ U ∈ S, ¬ (Meets F U ↔ Meets F' U)
def RecordTests (T : Ω → τ) : Set (Set Ω) := {U | ∃ V : Set τ, U = T ⁻¹' V}
/-- `S` guards `q`: each return of dropped courses that unfixes `q` at some record is noticed. -/
def Guards (T : Ω → τ) (q : Ω → α) (G H : Set Ω) (S : Set (Set Ω)) : Prop :=
  ∀ K ⊆ G \ H, (∃ t, ¬ Fixed T q (H ∪ K) t) → TellsApart S H (H ∪ K)
/-- the courses lying in some test of `S` that `H` does not meet -/
def Alarm (H : Set Ω) (S : Set (Set Ω)) : Set Ω := {w | ∃ U ∈ S, ¬ Meets H U ∧ w ∈ U}

theorem tellsApart_union (S : Set (Set Ω)) (H K : Set Ω) :
    TellsApart S H (H ∪ K) ↔ ∃ U ∈ S, ¬ Meets H U ∧ Meets K U := by
  constructor
  · rintro ⟨U, hU, h⟩
    refine ⟨U, hU, ?_⟩
    by_cases a : Meets H U
    · exact absurd ⟨fun ⟨w, h1, h2⟩ => ⟨w, Or.inl h1, h2⟩, fun _ => a⟩ h
    · refine ⟨a, ?_⟩
      by_contra b
      apply h
      refine ⟨fun x => absurd x a, ?_⟩
      rintro ⟨w, h1 | h1, h2⟩
      · exact ⟨w, h1, h2⟩
      · exact absurd ⟨w, h1, h2⟩ b
  · rintro ⟨U, hU, a, w, h1, h2⟩
    exact ⟨U, hU, fun h => a (h.2 ⟨w, Or.inr h1, h2⟩)⟩

/-- Exact criterion for a guard. -/
theorem guards_iff (T : Ω → τ) (q : Ω → α) {G H : Set Ω} (hH : H ⊆ G) (S : Set (Set Ω)) :
    Guards T q G H S ↔ ∀ t, Fixed T q (G \ Alarm H S) t := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨t, ht⟩ := hc
    have e : H ∪ ((G \ Alarm H S) \ H) = G \ Alarm H S := by
      ext w
      constructor
      · rintro (a | a)
        · exact ⟨hH a, fun ⟨U, _, b, c⟩ => b ⟨w, a, c⟩⟩
        · exact a.1
      · intro a
        by_cases b : w ∈ H
        · exact Or.inl b
        · exact Or.inr ⟨a, b⟩
    have := h ((G \ Alarm H S) \ H) (fun w a => ⟨a.1.1, a.2⟩) ⟨t, by rw [e]; exact ht⟩
    rw [tellsApart_union] at this
    obtain ⟨U, hU, a, w, b, c⟩ := this
    exact b.1.2 ⟨U, hU, a, c⟩
  · rintro h K hK ⟨t, ht⟩
    by_contra hn
    rw [tellsApart_union] at hn
    apply ht
    have sub : H ∪ K ⊆ G \ Alarm H S := by
      rintro w (a | a)
      · exact ⟨hH a, fun ⟨U, _, b, c⟩ => b ⟨w, a, c⟩⟩
      · exact ⟨(hK a).1, fun ⟨U, hU, b, c⟩ => hn ⟨U, hU, b, w, a, c⟩⟩
    exact fun w hw v hv => h t w (sub hw) v (sub hv)

theorem alarm_record (T : Ω → τ) (H : Set Ω) :
    Alarm H (RecordTests T) = {w | Against T H (T w)} := by
  ext w
  constructor
  · rintro ⟨U, ⟨V, rfl⟩, a, b⟩ ⟨v, hv, e⟩
    exact a ⟨v, hv, by simpa [e] using b⟩
  · intro h
    exact ⟨T ⁻¹' {T w}, ⟨_, rfl⟩, fun ⟨v, hv, e⟩ => h ⟨v, hv, e⟩, rfl⟩

/-- The record can guard the assumption only where the assumption was not needed. -/
theorem record_guards_iff (T : Ω → τ) (q : Ω → α) {G H : Set Ω} (hH : H ⊆ G) :
    Guards T q G H (RecordTests T) ↔ ∀ t, Arises T H t → Fixed T q G t := by
  rw [guards_iff T q hH, alarm_record]
  constructor
  · intro h t ht w hw v hv e1 e2
    exact h t w ⟨hw, by simpa [Against, e1] using ht⟩ v ⟨hv, by simpa [Against, e2] using ht⟩ e1 e2
  · intro h t w hw v hv e1 e2
    refine h t ?_ w hw.1 v hv.1 e1 e2
    have := hw.2
    simpa [Against, e1] using this

/-- Harmless returns, when `q` is fixed at every record in `H`. -/
theorem fixed_union_iff (T : Ω → τ) (q : Ω → α) {H : Set Ω} (hf : ∀ t, Fixed T q H t) (K : Set Ω) :
    (∀ t, Fixed T q (H ∪ K) t) ↔
      (∀ k ∈ K, ∀ h ∈ H, T k = T h → q k = q h) ∧ ∀ t, Against T H t → Fixed T q K t := by
  constructor
  · intro h
    exact ⟨fun k hk w hw e => h (T w) k (.inr hk) w (.inl hw) e rfl,
      fun t _ w hw v hv => h t w (.inr hw) v (.inr hv)⟩
  · rintro ⟨h1, h2⟩ t w hw v hv e1 e2
    by_cases a : Arises T H t
    · obtain ⟨u, hu, e⟩ := a
      have key : ∀ x ∈ H ∪ K, T x = t → q x = q u := by
        rintro x (hx | hx) ex
        · exact hf t x hx u hu ex e
        · exact h1 x hx u hu (ex.trans e.symm)
      rw [key w hw e1, key v hv e2]
    · have key : ∀ x ∈ H ∪ K, T x = t → x ∈ K := by
        rintro x (hx | hx) ex
        · exact absurd ⟨x, hx, ex⟩ a
        · exact hx
      exact h2 t a w (key w hw e1) v (key v hv e2) e1 e2

/-- A largest harmless return exists iff the background fixes `q` at each record that speaks
against the assumption. -/
theorem greatest_iff (T : Ω → τ) (q : Ω → α) {G H : Set Ω} (hf : ∀ t, Fixed T q H t) :
    (∃ K, IsGreatest {K | K ⊆ G \ H ∧ ∀ t, Fixed T q (H ∪ K) t} K) ↔
      ∀ t, Against T H t → Fixed T q G t := by
  constructor
  · rintro ⟨K, ⟨_, hK⟩, hmax⟩ t ht w hw v hv e1 e2
    have one : ∀ x ∈ G, T x = t → x ∈ K := by
      intro x hx ex
      have hxH : x ∉ H := fun h => ht ⟨x, h, ex⟩
      refine hmax (a := {x}) ⟨by rintro _ rfl; exact ⟨hx, hxH⟩, ?_⟩ rfl
      rw [fixed_union_iff T q hf]
      refine ⟨?_, ?_⟩
      · rintro _ rfl h hh e
        exact absurd ⟨h, hh, e.symm.trans ex⟩ ht
      · rintro s _ _ rfl _ rfl _ _; rfl
    exact hK t w (.inr (one w hw e1)) v (.inr (one v hv e2)) e1 e2
  · intro h
    refine ⟨{k | k ∈ G \ H ∧ ∀ x ∈ H, T k = T x → q k = q x}, ⟨fun k hk => hk.1, ?_⟩, ?_⟩
    · rw [fixed_union_iff T q hf]
      exact ⟨fun k hk => hk.2, fun t ht w hw v hv => h t ht w hw.1.1 v hv.1.1⟩
    · rintro K ⟨h1, h2⟩ k hk
      rw [fixed_union_iff T q hf] at h2
      exact ⟨h1 hk, h2.1 k hk⟩

/-- Unnoticed and harmless together: the returned courses add no new (record, value) pair. -/
theorem unnoticed_harmless_iff (T : Ω → τ) (q : Ω → α) {H : Set Ω} (hf : ∀ t, Fixed T q H t)
    (K : Set Ω) :
    (¬ TellsApart (RecordTests T) H (H ∪ K) ∧ ∀ t, Fixed T q (H ∪ K) t) ↔
      ∀ k ∈ K, ∃ h ∈ H, T h = T k ∧ q h = q k := by
  rw [tellsApart_union]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    by_contra hc
    have : ¬ Arises T H (T k) := by
      rintro ⟨h, hh, e⟩
      exact hc ⟨h, hh, e, h2 (T k) h (.inl hh) k (.inr hk) e rfl⟩
    exact h1 ⟨T ⁻¹' {T k}, ⟨_, rfl⟩, fun ⟨v, hv, e⟩ => this ⟨v, hv, e⟩, k, hk, rfl⟩
  · intro h
    constructor
    · rintro ⟨_, ⟨V, rfl⟩, a, k, hk, b⟩
      obtain ⟨x, hx, e, _⟩ := h k hk
      exact a ⟨x, hx, by simpa [e] using b⟩
    · intro t
      have key : ∀ x ∈ H ∪ K, ∃ y ∈ H, T y = T x ∧ q y = q x := by
        rintro x (hx | hx)
        · exact ⟨x, hx, rfl, rfl⟩
        · exact h x hx
      intro w hw v hv e1 e2
      obtain ⟨a, ha, a1, a2⟩ := key w hw
      obtain ⟨b, hb, b1, b2⟩ := key v hv
      rw [← a2, ← b2]
      exact hf t a ha b hb (a1.trans e1) (b1.trans e2)

/-- `t` vouches for `H` iff, at `t`, assuming `H` settles nothing that `G` leaves open, whatever the question. -/
theorem vouches_iff (T : Ω → τ) {G H : Set Ω} (hH : H ⊆ G) (t : τ) (ha : Arises T H t) :
    Vouches T G H t ↔ ∀ q : Ω → Prop, Fixed T q H t → Fixed T q G t := by
  constructor
  · intro h q hq w hw v hv e1 e2
    exact hq w (h w hw e1) v (h v hv e2) e1 e2
  · intro h w hw e
    obtain ⟨v, hv, ev⟩ := ha
    have := h (· ∈ H) (fun a ha b hb _ _ => by simp [ha, hb]) w hw v (hH hv) e ev
    have this : (w ∈ H) = (v ∈ H) := this
    rw [this]; exact hv

theorem vouches_iInter {ι : Type*} (T : Ω → τ) (G : Set Ω) (H : ι → Set Ω) (t : τ) :
    Vouches T G (⋂ i, H i) t ↔ ∀ i, Vouches T G (H i) t := by
  simp only [Vouches, mem_iInter]
  exact ⟨fun h i w a b => h w a b i, fun h w a b i => h i w a b⟩

theorem vouches_trans (T : Ω → τ) {G H H' : Set Ω} {t : τ} (h : Vouches T G H t)
    (h' : Vouches T H H' t) : Vouches T G H' t := fun w a b => h' w (h w a b) b

/-- One record, two courses: the record speaks against neither of two assumptions but against both together. -/
theorem against_inter_fails : ∃ (T : Bool → Unit) (H H' : Set Bool),
    ¬ Against T H () ∧ ¬ Against T H' () ∧ Against T (H ∩ H') () := by
  refine ⟨fun _ => (), {true}, {false}, not_not.2 ⟨true, rfl, rfl⟩, not_not.2 ⟨false, rfl, rfl⟩, ?_⟩
  rintro ⟨w, ⟨h1, h2⟩, _⟩
  simp only [mem_singleton_iff] at h1 h2
  exact absurd (h1.symm.trans h2) (by simp)

/-! ### the instance -/
section inst
variable {δ : Type*}
def BG (δ : Type*) : Set (Set δ × Set δ) := {w | w.2 ⊆ w.1}
def Asm (B : Set δ) : Set (Set δ × Set δ) := {w | w.2 ⊆ w.1 ∧ w.1 ⊆ B}
def Rec (w : Set δ × Set δ) : Set δ := w.2

theorem inst_vouches_iff (B E : Set δ) : Vouches Rec (BG δ) (Asm B) E ↔ B = univ := by
  constructor
  · intro h
    exact univ_subset_iff.1 (h (univ, E) (subset_univ _) rfl).2
  · rintro rfl w hw _
    exact ⟨hw, subset_univ _⟩

theorem inst_against_iff (B E : Set δ) : Against Rec (Asm B) E ↔ ¬ E ⊆ B := by
  refine not_congr ⟨?_, fun h => ⟨(E, E), ⟨subset_rfl, h⟩, rfl⟩⟩
  rintro ⟨w, ⟨h1, h2⟩, rfl⟩
  exact h1.trans h2

theorem inst_fixed_iff (B E : Set δ) (f : Set δ → α) :
    Fixed Rec (fun w => f w.1) (Asm B) E ↔ ∀ D, E ⊆ D → D ⊆ B → f D = f E := by
  constructor
  · intro h D h1 h2
    exact h (D, E) ⟨h1, h2⟩ (E, E) ⟨subset_rfl, h1.trans h2⟩ rfl rfl
  · rintro h w ⟨a, b⟩ v ⟨c, d⟩ rfl e
    exact (h _ a b).trans (h _ (by rw [← e]; exact c) d).symm

/-- "No difference in W" is settled by a record showing none there iff it was assumed. -/
theorem inst_absence (B E W : Set δ) (hE : E ⊆ B) (hW : Disjoint E W) :
    Fixed Rec (fun w => Disjoint w.1 W) (Asm B) E ↔ Disjoint B W := by
  rw [inst_fixed_iff B E (fun D => Disjoint D W)]
  constructor
  · intro h; exact (h B hE subset_rfl).symm ▸ hW
  · intro h D _ hD
    exact propext ⟨fun _ => hW, fun _ => h.mono_left hD⟩

/-- For questions about the real differences, the record guards `D ⊆ B` iff the question is constant. -/
theorem inst_guard (B : Set δ) (f : Set δ → α) :
    Guards Rec (fun w => f w.1) (BG δ) (Asm B) (RecordTests Rec) ↔ ∀ D, f D = f ∅ := by
  rw [record_guards_iff _ _ (show Asm B ⊆ BG δ from fun w hw => hw.1)]
  constructor
  · intro h D
    exact h ∅ ⟨(∅, ∅), ⟨subset_rfl, empty_subset _⟩, rfl⟩ (D, ∅) (show (∅ : Set δ) ⊆ D from empty_subset _)
      (∅, ∅) (show (∅ : Set δ) ⊆ ∅ from subset_rfl) rfl rfl
  · intro h t _ w _ v _ _ _
    simp only [h w.1, h v.1]
end inst
#print axioms guards_iff
#print axioms record_guards_iff
#print axioms fixed_union_iff
#print axioms greatest_iff
#print axioms unnoticed_harmless_iff
#print axioms vouches_iff
#print axioms vouches_iInter
#print axioms vouches_trans
#print axioms against_inter_fails
#print axioms inst_vouches_iff
#print axioms inst_against_iff
#print axioms inst_fixed_iff
#print axioms inst_absence
#print axioms inst_guard
end F1
