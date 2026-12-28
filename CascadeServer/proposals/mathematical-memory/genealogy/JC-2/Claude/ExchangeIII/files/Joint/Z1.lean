import Y1Main

/-! Several parties over one order. When can a party be found wrong without naming the right answer? -/
set_option autoImplicit false
namespace Z1
open Classical Y1 _root_.Inquiry.Resolution

/-! ## 1. One party judged: every standard is a set of admitted situations -/
section Order
variable {P : Type*} [PartialOrder P]

/-- The sayings `S` can stand together. -/
def Coherent (S : Set P) : Prop := ∃ x, ∀ s ∈ S, x ≤ s

/-- `OK S`: whoever has said exactly `S` is not wrong. No clause mentions a right answer. -/
structure Standard (OK : Set P → Prop) : Prop where
  /-- one is not made wrong by consequences of what one said; so taking back never makes one wrong -/
  conseq : ∀ S T, OK S → (∀ t ∈ T, ∀ x, (∀ s ∈ S, x ≤ s) → x ≤ t) → OK T
  /-- somebody can be found wrong -/
  finds : ∃ S, ¬ OK S
  /-- saying nothing is not wrong -/
  silent : OK ∅
  /-- challenge: who is not wrong can answer any question in full and still not be wrong -/
  answers : ∀ S, OK S → ∀ d : P → Bool, ∃ y, Settled d y ∧ OK (insert y S)

/-- MAIN 1. Standards are exactly the non-empty sets `K` of admitted situations. -/
theorem standard_iff (h : ∃ S : Set P, ¬ Coherent S) (OK : Set P → Prop) :
    Standard OK ↔ ∃ K : Set P, K.Nonempty ∧ (∀ w ∈ K, IsMin w) ∧ ∀ S, OK S ↔ ∃ w ∈ K, ∀ s ∈ S, w ≤ s := by
  constructor
  · intro st
    have coh : ∀ S, OK S → Coherent S := fun S hS => by
      by_contra k
      obtain ⟨T, hT⟩ := st.finds
      exact hT (st.conseq S T hS fun t _ x hx => (k ⟨x, hx⟩).elim)
    obtain ⟨d, hd⟩ := hardest (P := P)
    have key : ∀ S, OK S → ∃ w, IsMin w ∧ OK {w} ∧ ∀ s ∈ S, w ≤ s := fun S hS => by
      obtain ⟨y, hy, ho⟩ := st.answers S hS d
      have my := (hd y).1 hy
      obtain ⟨x, hx⟩ := coh _ ho
      have hxy := hx y (Set.mem_insert _ _)
      refine ⟨y, my, st.conseq _ _ ho ?_, fun s hs => (my hxy).trans (hx s (Set.mem_insert_of_mem _ hs))⟩
      rintro t rfl z hz; exact hz _ (Set.mem_insert _ _)
    obtain ⟨w, m, o, -⟩ := key ∅ st.silent
    refine ⟨{w | IsMin w ∧ OK {w}}, ⟨w, m, o⟩, fun _ h => h.1, fun S => ⟨fun hS => ?_, ?_⟩⟩
    · obtain ⟨w, m, o, l⟩ := key S hS; exact ⟨w, ⟨m, o⟩, l⟩
    · rintro ⟨w, ⟨_, o⟩, l⟩
      exact st.conseq _ _ o fun t ht x hx => (hx w rfl).trans (l t ht)
  · rintro ⟨K, ⟨k, hk⟩, m, e⟩
    refine ⟨fun S T hS hT => ?_, ?_, (e _).2 ⟨k, hk, by simp⟩, fun S hS d => ?_⟩
    · obtain ⟨w, hw, l⟩ := (e S).1 hS
      exact (e T).2 ⟨w, hw, fun t ht => hT t ht w l⟩
    · obtain ⟨S, hS⟩ := h
      exact ⟨S, fun o => let ⟨w, _, l⟩ := (e S).1 o; hS ⟨w, l⟩⟩
    · obtain ⟨w, hw, l⟩ := (e S).1 hS
      refine ⟨w, settled_min d (m w hw), (e _).2 ⟨w, hw, ?_⟩⟩
      rintro s (rfl | hs)
      exacts [le_rfl, l s hs]

def BlindOK (OK : Set P → Prop) : Prop := ∀ (e : P ≃o P) S, OK S → OK (e '' S)

/-- MAIN 2. Coherence is the only blind standard iff no situation can be told from another by the order. -/
theorem blind_unique_iff (h : ∃ S : Set P, ¬ Coherent S) (sit : ∀ c : P, ∃ w ≤ c, IsMin w) :
    (∀ OK : Set P → Prop, Standard OK → BlindOK OK → ∀ S, OK S ↔ Coherent S) ↔
      ∀ w w' : P, IsMin w → IsMin w' → ∃ e : P ≃o P, e w = w' := by
  constructor
  · intro u w w' m m'
    have := u (fun S => ∃ k ∈ {k | ∃ e : P ≃o P, e w = k}, ∀ s ∈ S, k ≤ s)
      ((standard_iff h _).2 ⟨{k | ∃ e : P ≃o P, e w = k}, ⟨w, OrderIso.refl P, rfl⟩, by
        rintro _ ⟨e, rfl⟩ y hy
        have := m ((e.symm_apply_le).2 hy)
        exact (e.le_symm_apply).1 this, fun _ => Iff.rfl⟩)
      (by rintro e S ⟨_, ⟨f, rfl⟩, l⟩
          refine ⟨_, ⟨f.trans e, rfl⟩, ?_⟩
          rintro _ ⟨s, hs, rfl⟩; exact e.monotone (l s hs)) {w'}
    obtain ⟨k, ⟨e, he⟩, l⟩ := this.2 ⟨w', by simp⟩
    have l := l w' rfl
    exact ⟨e, he.trans (le_antisymm l (m' l))⟩
  · intro hom OK st b S
    obtain ⟨K, ⟨k, hk⟩, m, e⟩ := (standard_iff h OK).1 st
    refine ⟨fun o => let ⟨w, _, l⟩ := (e S).1 o; ⟨w, l⟩, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨w, hw, mw⟩ := sit x
    obtain ⟨f, rfl⟩ := hom k w (m k hk) mw
    have o := b f {k} ((e _).2 ⟨k, hk, by simp⟩)
    refine st.conseq _ _ o fun t ht z hz => ?_
    exact (hz (f k) ⟨k, rfl, rfl⟩).trans (hw.trans (hx t ht))

/-- Challenge brings down exactly the incoherent: the others can answer every question and stay coherent. -/
theorem holds_out_iff (sit : ∀ c : P, ∃ w ≤ c, IsMin w) (S : Set P) :
    Coherent S ↔ ∃ ans : (P → Bool) → P, (∀ d, Settled d (ans d)) ∧ Coherent (S ∪ Set.range ans) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw, m⟩ := sit x
    refine ⟨fun _ => w, fun d => settled_min d m, w, ?_⟩
    rintro s (hs | ⟨_, rfl⟩)
    exacts [hw.trans (hx s hs), le_rfl]
  · rintro ⟨_, _, x, hx⟩; exact ⟨x, fun s hs => hx s (.inl hs)⟩

/-- In a minimal conflict every saying is excluded by the holder's other sayings: taking back does not say which. -/
theorem conflict_is_even {S : Set P} (bad : ¬ Coherent S) (mn : ∀ T ⊂ S, Coherent T) :
    ∀ s ∈ S, Coherent (S \ {s}) ∧ ∀ x, (∀ t ∈ S \ {s}, x ≤ t) → ¬ ∃ y, y ≤ x ∧ y ≤ s := by
  refine fun s hs => ⟨mn _ ⟨Set.sdiff_subset, fun h => (h hs).2 rfl⟩, ?_⟩
  rintro x hx ⟨y, hy, hys⟩
  refine bad ⟨y, fun t ht => ?_⟩
  by_cases e : t = s
  exacts [e ▸ hys, hy.trans (hx t ⟨ht, e⟩)]

/-- `s` can be brought down by other things its holder says. -/
def Contested (S : Set P) (s : P) : Prop := ∃ T ⊆ S, T.Finite ∧ Coherent T ∧ ¬ Coherent (insert s T)
/-- Contested differs from uncontested, but what contests is itself contested: a fault never falls on one saying alone. -/
theorem contest_is_mutual {S : Set P} {s : P} (hs : s ∈ S) (h : Contested S s) :
    ∃ t ∈ S, t ≠ s ∧ Contested S t := by
  obtain ⟨T, hT, fT, cT, bad⟩ := h
  have fin : {M | M ⊆ T ∧ ¬ Coherent (insert s M)}.Finite := fT.finite_subsets.subset fun _ h => h.1
  obtain ⟨M, hM, mn'⟩ := fin.exists_le_minimal (a := T) ⟨subset_rfl, bad⟩
  have mn : ¬ Coherent (insert s M) ∧ ∀ L, ¬ Coherent (insert s L) → L ⊆ M → M ⊆ L :=
    ⟨mn'.1.2, fun L h1 h2 => mn'.2 ⟨h2.trans hM, h1⟩ h2⟩
  have ne : M.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    exact mn.1 ⟨s, by simp [e]⟩
  obtain ⟨t, ht⟩ := ne
  have co : Coherent (insert s (M \ {t})) := by
    by_contra k
    exact (mn.2 _ k Set.sdiff_subset ht).2 rfl
  refine ⟨t, hT (hM ht), ?_, insert s (M \ {t}), ?_, ((fT.subset hM).subset Set.sdiff_subset).insert s, co, ?_⟩
  · rintro rfl
    obtain ⟨x, hx⟩ := cT
    exact mn.1 ⟨x, fun u hu => hx u (hM (hu.elim (fun e => e ▸ ht) id))⟩
  · rintro u (rfl | hu)
    exacts [hs, hT (hM hu.1)]
  · rintro ⟨x, hx⟩
    refine mn.1 ⟨x, fun u hu => ?_⟩
    rcases hu with rfl | hu
    · exact hx _ (.inr (.inl rfl))
    · by_cases e : u = t
      exacts [hx _ (.inl e), hx _ (.inr (.inr ⟨hu, e⟩))]
/-- Smallest case with both kinds: of three sayings two contest each other and the third is untouched. -/
theorem contest_separates : ∃ S : Set {s : Set Bool // s.Nonempty}, (∃ s ∈ S, Contested S s) ∧ ∃ s ∈ S, ¬ Contested S s := by
  let a : {s : Set Bool // s.Nonempty} := ⟨{true}, true, rfl⟩
  let b : {s : Set Bool // s.Nonempty} := ⟨{false}, false, rfl⟩
  let c : {s : Set Bool // s.Nonempty} := ⟨Set.univ, true, trivial⟩
  refine ⟨{a, b, c}, ⟨a, by simp, {b}, by simp, Set.finite_singleton b, ⟨b, by simp⟩, ?_⟩, c, by simp, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := x.2
    have h1 : w = true := hx a (by simp) hw
    have h2 : w = false := hx b (by simp) hw
    simp [h1] at h2
  · rintro ⟨T, _, _, ⟨x, hx⟩, k⟩
    refine k ⟨x, ?_⟩
    rintro t (rfl | ht)
    exacts [Set.subset_univ _, hx t ht]

/-- `F` cannot be taken back, `S` can. Some coherent retreat keeps `s` iff `F` does not exclude `s`. -/
theorem forced_out_iff (F S : Set P) {s : P} (hs : s ∈ S) :
    (∀ T ⊆ S, Coherent (F ∪ T) → s ∉ T) ↔ ¬ Coherent (insert s F) := by
  constructor
  · rintro h ⟨x, hx⟩
    refine h {s} (by simpa using hs) ⟨x, ?_⟩ rfl
    rintro t (ht | rfl)
    exacts [hx t (.inr ht), hx _ (.inl rfl)]
  · rintro h T _ ⟨x, hx⟩ k
    refine h ⟨x, ?_⟩
    rintro t (rfl | ht)
    exacts [hx _ (.inr k), hx t (.inl ht)]
/-- With nothing irrevocable, no saying that could stand alone is ever forced out. -/
theorem nothing_forced (S : Set P) {s : P} (hs : s ∈ S) : ∃ T ⊆ S, Coherent T ∧ s ∈ T :=
  ⟨{s}, by simpa using hs, ⟨s, by simp⟩, rfl⟩
end Order

/-- Y1's next problem. Two plans, a rule blind to the names of deeds: opposed constant plans are both
wrong or neither, so no such rule agrees with an outside standard. -/
theorem two_plans {P E : Type*} (Acc : (P → E) → (P → E) → P → Prop)
    (u : ∀ (π : Equiv.Perm E) d d' c, Acc (π ∘ d) (π ∘ d') c ↔ Acc d d' c) :
    (∀ e e' c, Acc (fun _ => e) (fun _ => e') c ↔ Acc (fun _ => e') (fun _ => e) c) ∧
      ∀ q : P → E, Nontrivial E → Nonempty P → ¬ ∀ d d' c, Acc d d' c ↔ d c = q c := by
  have k : ∀ e e' c, Acc (fun _ => e) (fun _ => e') c ↔ Acc (fun _ => e') (fun _ => e) c := fun e e' c => by
    rw [← u (Equiv.swap e e')]
    simp [Function.comp_def]
  refine ⟨k, fun q _ ⟨c⟩ h => ?_⟩
  obtain ⟨e, he⟩ := exists_ne (q c)
  exact he ((h _ _ c).1 ((k (q c) e c).1 ((h _ _ c).2 rfl)))

/-! ## 2. Several parties: what symmetry leaves. `r i` = the situations in which all `i` says holds -/
section Parties
variable {N : Type}

/-- Which groups can be exactly the ones who are right. -/
def pattern {W : Type} (r : N → Set W) : Set (Set N) := Set.range fun w => {i | w ∈ r i}

abbrev Rule (N : Type) := ∀ W : Type, (N → Set W) → N → Prop
/-- Blind to situations: neither renaming them nor splitting them by an idle distinction matters. -/
def Blind (V : Rule N) : Prop := ∀ (W W' : Type) (f : W' → W), f.Surjective →
  ∀ r i, V W' (fun j => f ⁻¹' r j) i ↔ V W r i
/-- Blind to the names of parties. -/
def Fair (V : Rule N) : Prop := ∀ W (r : N → Set W) (σ : Equiv.Perm N) i, V W (r ∘ σ) i ↔ V W r (σ i)

theorem pattern_pull {W W' : Type} {f : W' → W} (hf : f.Surjective) (r : N → Set W) :
    pattern (fun j => f ⁻¹' r j) = pattern r := hf.range_comp fun w => {i | w ∈ r i}

/-- MAIN 3. A blind rule sees exactly which groups could be right together, and nothing else. -/
theorem blind_iff (V : Rule N) : Blind V ↔
    ∀ W W' (r : N → Set W) (r' : N → Set W'), pattern r = pattern r' → ∀ i, V W r i ↔ V W' r' i := by
  constructor
  · intro b W W' r r' h i
    let Z := {z : W × W' // {i | z.1 ∈ r i} = {i | z.2 ∈ r' i}}
    have s1 : (fun z : Z => z.1.1).Surjective := fun w => by
      obtain ⟨w', e⟩ : {i | w ∈ r i} ∈ pattern r' := h ▸ ⟨w, rfl⟩
      exact ⟨⟨(w, w'), e.symm⟩, rfl⟩
    have s2 : (fun z : Z => z.1.2).Surjective := fun w' => by
      obtain ⟨w, e⟩ : {i | w' ∈ r' i} ∈ pattern r := h ▸ ⟨w', rfl⟩
      exact ⟨⟨(w, w'), e⟩, rfl⟩
    rw [← b _ _ _ s1, ← b _ _ _ s2]
    have : (fun j => (fun z : Z => z.1.1) ⁻¹' r j) = fun j => (fun z : Z => z.1.2) ⁻¹' r' j :=
      funext fun j => Set.ext fun z => Set.ext_iff.1 z.2 j
    rw [this]
  · exact fun h W W' f hf r i => h _ _ _ _ (pattern_pull hf r) i

theorem pattern_perm {W W' : Type} {r : N → Set W} {r' : N → Set W'} (h : pattern r = pattern r')
    (σ : Equiv.Perm N) : pattern (r ∘ σ) = pattern (r' ∘ σ) := by
  have e : ∀ {Z : Type} (t : N → Set Z), pattern (t ∘ σ) = (fun G => σ ⁻¹' G) '' pattern t := fun t => by
    unfold pattern; rw [← Set.range_comp]; rfl
  rw [e, e, h]

/-- MAIN 4. Exactly what must break the symmetry: some rule parts `i` from `j` iff no exchange of
parties taking `i` to `j` leaves the possible groups as they were. -/
theorem separable_iff {W : Type} (r : N → Set W) (i j : N) :
    (∃ V : Rule N, Blind V ∧ Fair V ∧ V W r i ∧ ¬ V W r j) ↔
      ¬ ∃ σ : Equiv.Perm N, pattern (r ∘ σ) = pattern r ∧ σ i = j := by
  constructor
  · rintro ⟨V, b, f, hi, hj⟩ ⟨σ, hσ, rfl⟩
    exact hj ((f W r σ i).1 (((blind_iff V).1 b _ _ _ _ hσ i).2 hi))
  · intro h
    refine ⟨fun _ t k => ∃ σ : Equiv.Perm N, pattern (t ∘ σ) = pattern r ∧ σ i = k, (blind_iff _).2 ?_, ?_,
      ⟨1, rfl, rfl⟩, h⟩
    · intro _ _ t t' e k
      exact exists_congr fun σ => by rw [pattern_perm e σ]
    · intro _ t τ k
      constructor
      · rintro ⟨σ, h, rfl⟩; exact ⟨τ * σ, h, rfl⟩
      · rintro ⟨σ, h, e⟩
        refine ⟨τ⁻¹ * σ, ?_, by simp [e]⟩
        rw [← h]; congr 1; funext a; simp

/-- Symmetry gives no direction: the opposite of a blind and fair rule is blind and fair. -/
theorem opposite {V : Rule N} (b : Blind V) (f : Fair V) :
    Blind (fun W r i => ¬ V W r i) ∧ Fair (fun W r i => ¬ V W r i) :=
  ⟨fun W W' g hg r i => not_congr (b W W' g hg r i), fun W r σ i => not_congr (f W r σ i)⟩

/-- Direction comes from absurdity: the party cannot be right in any situation. -/
def Wrong : Rule N := fun _ r i => r i = ∅
theorem wrong_blind_fair : Blind (Wrong (N := N)) ∧ Fair (Wrong (N := N)) :=
  ⟨fun _ _ f hf r i => by
    unfold Wrong
    exact ⟨fun h => hf.preimage_injective (h.trans Set.preimage_empty.symm), fun h => by simp [h]⟩,
   fun _ _ _ _ => Iff.rfl⟩
/-- `Wrong` is the greatest rule whose verdicts hold whatever the situation. -/
theorem sound_iff (V : Rule N) : (∀ W r i, V W r i → ∀ w, w ∉ r i) ↔ ∀ W r i, V W r i → Wrong W r i := by
  simp only [Wrong, Set.eq_empty_iff_forall_notMem]
end Parties

/-! ### Two parties -/

/-- MAIN 5. Two parties can be told apart iff one says strictly more than the other. -/
theorem two_separable_iff {W : Type} (r : Bool → Set W) :
    (∃ V : Rule Bool, Blind V ∧ Fair V ∧ V W r true ∧ ¬ V W r false) ↔ r true ⊂ r false ∨ r false ⊂ r true := by
  have sw : ∀ G : Set Bool, (Equiv.boolNot : Bool → Bool) ⁻¹' ((Equiv.boolNot : Bool → Bool) ⁻¹' G) = G :=
    fun G => Set.ext fun b => by simp
  rw [separable_iff, ← not_iff_not, not_not]
  constructor
  · rintro ⟨σ, h, e⟩
    have hσ : σ false = true := by
      cases k : σ false with
      | true => rfl
      | false => exact absurd (σ.injective (e.trans k.symm)) (by decide)
    have go : ∀ a b, σ a = b → σ b = a → r a ⊆ r b → r b ⊆ r a := fun a b ha hb hs w hw => by
      by_contra k
      obtain ⟨v, hv⟩ : {i | w ∈ r i} ∈ pattern (r ∘ σ) := h ▸ ⟨w, rfl⟩
      have h1 := Set.ext_iff.1 hv a; have h2 := Set.ext_iff.1 hv b
      simp only [Set.mem_ofPred_eq, Function.comp, ha, hb] at h1 h2
      exact k (h1.1 (hs (h2.2 hw)))
    rintro (k | k)
    exacts [k.2 (go _ _ e hσ k.1), k.2 (go _ _ hσ e k.1)]
  · intro h
    have g : ∀ a, ∀ w, w ∈ r a → w ∉ r (!a) → ∃ v, v ∈ r (!a) ∧ v ∉ r a := by
      intro a w h1 h2
      by_contra k; push Not at k
      cases a
      · exact h (.inl ⟨k, fun s => h2 (s h1)⟩)
      · exact h (.inr ⟨k, fun s => h2 (s h1)⟩)
    have sub : pattern (r ∘ Equiv.boolNot) ⊆ pattern r := by
      rintro _ ⟨w, rfl⟩
      by_cases t : w ∈ r true <;> by_cases f : w ∈ r false
      · exact ⟨w, Set.ext fun b => by cases b <;> simp [t, f]⟩
      · obtain ⟨v, h1, h2⟩ := g true w t f
        exact ⟨v, Set.ext fun b => by cases b <;> simp_all⟩
      · obtain ⟨v, h1, h2⟩ := g false w f t
        exact ⟨v, Set.ext fun b => by cases b <;> simp_all⟩
      · exact ⟨w, Set.ext fun b => by cases b <;> simp [t, f]⟩
    refine ⟨Equiv.boolNot, sub.antisymm fun G hG => ?_, rfl⟩
    have e : pattern (r ∘ Equiv.boolNot) = (fun G => (Equiv.boolNot : Bool → Bool) ⁻¹' G) '' pattern r := by
      unfold pattern; rw [← Set.range_comp]; rfl
    rw [e] at sub ⊢
    exact ⟨_, sub ⟨G, hG, rfl⟩, sw G⟩

/-- Two coherent parties who contradict each other: both wrong or neither. -/
theorem dispute_tied {W : Type} {r : Bool → Set W} (h1 : (r true).Nonempty) (h2 : (r false).Nonempty)
    (dis : Disjoint (r true) (r false)) {V : Rule Bool} (b : Blind V) (f : Fair V) :
    V W r true ↔ V W r false := by
  have no : ¬ (r true ⊂ r false ∨ r false ⊂ r true) := by
    rintro (h | h)
    · obtain ⟨w, hw⟩ := h1; exact Set.disjoint_left.1 dis hw (h.1 hw)
    · obtain ⟨w, hw⟩ := h2; exact Set.disjoint_left.1 dis (h.1 hw) hw
  have a := fun V b f h h' => no ((two_separable_iff r).1 ⟨V, b, f, h, h'⟩)
  have o := opposite b f
  exact ⟨fun h => by_contra fun k => a V b f h k,
    fun h => by_contra fun k => a _ o.1 o.2 k (not_not.2 h)⟩

/-- If only renaming is idle, counting situations decides: contradicted by more than half of them, one is wrong. -/
def Outweighed (W : Type) [Fintype W] (p q : Finset W) : Prop := Disjoint p q ∧ Fintype.card W < 2 * q.card
theorem outweighed_blind {W W' : Type} [Fintype W] [Fintype W'] (e : W ≃ W') (p q : Finset W) :
    Outweighed W' (p.map e.toEmbedding) (q.map e.toEmbedding) ↔ Outweighed W p q := by
  simp [Outweighed, Fintype.card_congr e]
theorem outweighed_not_both {W : Type} [Fintype W] (p q : Finset W) :
    ¬ (Outweighed W p q ∧ Outweighed W q p) := by
  rintro ⟨⟨d, h⟩, _, h'⟩
  have := Finset.card_union_of_disjoint d
  have := Finset.card_le_univ (p ∪ q)
  omega
theorem outweighed_finds : Outweighed (Fin 3) {0} {1, 2} ∧ ¬ Outweighed (Fin 3) {1, 2} {0} ∧
    ¬ Outweighed Bool {true} {false} := by unfold Outweighed; decide

/-- Three parties: "two are against you" is blind and fair, and condemns a party that may be the one who is right. -/
def TwoAgainst {N : Type} : Rule N := fun _ r i => ∃ j k, j ≠ k ∧ Disjoint (r j) (r i) ∧ Disjoint (r k) (r i)
theorem two_against {N : Type} : Blind (TwoAgainst (N := N)) ∧ Fair (TwoAgainst (N := N)) := by
  refine ⟨fun _ _ f hf r i => ?_, fun _ r σ i => ⟨?_, ?_⟩⟩
  · simp only [TwoAgainst, Set.disjoint_preimage_iff hf]
  · rintro ⟨j, k, h, a, b⟩; exact ⟨σ j, σ k, σ.injective.ne h, a, b⟩
  · rintro ⟨j, k, h, a, b⟩
    exact ⟨σ.symm j, σ.symm k, σ.symm.injective.ne h, by simpa using a, by simpa using b⟩
def trio : Fin 3 → Set Bool := fun i => if i = 2 then {false} else {true}
theorem two_against_unsound : TwoAgainst Bool trio 2 ∧ ¬ TwoAgainst Bool trio 0 ∧ false ∈ trio 2 := by
  refine ⟨⟨0, 1, by decide, by simp [trio], by simp [trio]⟩, ?_, by simp [trio]⟩
  have : ∀ j, Disjoint (trio j) (trio 0) → j = 2 := fun j => by
    unfold trio; by_cases h : j = 2 <;> simp [h]
  rintro ⟨j, k, h, a, b⟩
  exact h ((this j a).trans (this k b).symm)

/-! ## 3. The least addition: something directed between the parties -/

/-- Extra data `X` on which exchanging the parties acts by `τ`. -/
def BlindX {X : Type} (V : X → ∀ W : Type, Set W → Set W → Prop) : Prop :=
  ∀ x (W W' : Type) (f : W' → W), f.Surjective → ∀ p q, V x W' (f ⁻¹' p) (f ⁻¹' q) ↔ V x W p q
/-- MAIN 6. A contradiction between coherent parties is decidable with `x` iff `x` changes when they are exchanged.
`V x W p q` judges the holder of `p`; `V (τ x) W q p` the holder of `q`. -/
theorem addition_iff {X : Type} (τ : X → X) (x : X) {W : Type} {p q : Set W} (hp : p.Nonempty)
    (hq : q.Nonempty) (dis : Disjoint p q) :
    (∃ V : X → ∀ W : Type, Set W → Set W → Prop, BlindX V ∧ V x W p q ∧ ¬ V (τ x) W q p) ↔ τ x ≠ x := by
  constructor
  · rintro ⟨V, b, h, h'⟩ e
    rw [e] at h'
    let R : Rule Bool := fun W r i => V x W (r i) (r !i)
    have := dispute_tied (r := fun i => if i then p else q) (by simpa) (by simpa) (by simpa) (V := R)
      (fun W W' f hf r i => b x W W' f hf _ _)
      (fun W r σ i => by
        have : σ (!i) = !(σ i) := by
          have := σ.injective.ne (show (!i) ≠ i by cases i <;> decide)
          revert this; cases σ (!i) <;> cases σ i <;> decide
        simp only [R, Function.comp, this])
    simp only [R] at this
    exact h' (this.1 h)
  · exact fun e => ⟨fun y _ _ _ => y = x, fun _ _ _ _ _ _ _ => Iff.rfl, rfl, e⟩

section Uptake
variable {N W : Type}
/-- `U i j`: `i` stands on `j`'s word. What `i` holds: what it says and what is said by those it stands on, and so on. -/
def hold (U : N → N → Prop) (r : N → Set W) (i : N) : Set W := {w | ∀ j, Relation.ReflTransGen U i j → w ∈ r j}

theorem hold_none (r : N → Set W) (i : N) : hold (fun _ _ => False) r i = r i := by
  refine Set.ext fun w => ⟨fun h => h i .refl, fun h j hj => ?_⟩
  induction hj with
  | refl => exact h
  | tail _ k _ => exact k.elim
/-- Error passes only to those who stand on it. -/
theorem hold_sub {U : N → N → Prop} {i j : N} (h : Relation.ReflTransGen U i j) (r : N → Set W) :
    hold U r i ⊆ hold U r j := fun _ hw k hk => hw k (h.trans hk)
theorem hold_mutual {U : N → N → Prop} {i j : N} (h : U i j) (h' : U j i) (r : N → Set W) :
    hold U r i = hold U r j := (hold_sub (.single h) r).antisymm (hold_sub (.single h') r)
theorem hold_blind {W' : Type} (f : W' → W) (U : N → N → Prop) (r : N → Set W) (i : N) :
    hold U (fun j => f ⁻¹' r j) i = f ⁻¹' hold U r i := rfl
theorem hold_fair (U : N → N → Prop) (r : N → Set W) (σ : Equiv.Perm N) (i : N) :
    hold (fun a b => U (σ a) (σ b)) (r ∘ σ) i = hold U r (σ i) := by
  refine Set.ext fun w => ⟨fun h j hj => ?_, fun h j hj => h _ (hj.lift σ fun _ _ k => k)⟩
  have k : Relation.ReflTransGen (fun a b => U (σ a) (σ b)) (σ.symm (σ i)) (σ.symm j) :=
    hj.lift σ.symm fun a b k => by
      change U (σ (σ.symm a)) (σ (σ.symm b)); simpa using k
  rw [σ.symm_apply_apply] at k
  have := h _ k
  simpa using this

/-- `true` stands on the word of `false`. -/
def lean1 : Bool → Bool → Prop := fun i j => i = true ∧ j = false
theorem hold_lean (r : Bool → Set W) : hold lean1 r true = r true ∩ r false ∧ hold lean1 r false = r false := by
  constructor
  · refine Set.ext fun w => ⟨fun h => ⟨h _ .refl, h _ (.single ⟨rfl, rfl⟩)⟩, fun h j _ => ?_⟩
    cases j; exacts [h.2, h.1]
  · refine Set.ext fun w => ⟨fun h => h _ .refl, fun h j hj => ?_⟩
    rcases hj.cases_head with e | ⟨c, k, _⟩
    · exact e ▸ h
    · exact absurd k.1 (by decide)

/-- MAIN 7. Uptake by one side decides the dispute against it; no uptake leaves both standing, mutual uptake neither.
It can be undone by either saying or the uptake being taken back. -/
theorem uptake_decides {p q : Set W} (hp : p.Nonempty) (hq : q.Nonempty) (dis : Disjoint p q) :
    let r : Bool → Set W := fun i => if i then p else q
    (hold lean1 r true = ∅ ∧ (hold lean1 r false).Nonempty) ∧
    ((hold (fun _ _ => False) r true).Nonempty ∧ (hold (fun _ _ => False) r false).Nonempty) ∧
    (∀ i, hold (fun _ _ => True) r i = ∅) ∧
    (hold lean1 (fun i => if i then Set.univ else q) true).Nonempty ∧
    (hold lean1 (fun i => if i then p else Set.univ) true).Nonempty := by
  simp only [hold_lean, hold_none]
  refine ⟨⟨by simpa using dis.inter_eq, by simpa⟩, ⟨by simpa, by simpa⟩, fun i => ?_, by simpa, by simpa⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun w h => ?_
  have a := h true (.single trivial); have b := h false (.single trivial)
  exact Set.disjoint_left.1 dis (by simpa using a) (by simpa using b)

/-- Standing on another's word is not saying the same oneself: they agree now, and part when the other takes it back. -/
theorem uptake_not_repetition {p q : Set W} (hp : p.Nonempty) (dis : Disjoint p q) :
    hold lean1 (fun i => if i then p else q) true = hold (fun _ _ => False) (fun i : Bool => if i then p ∩ q else q) true ∧
    (hold lean1 (fun i => if i then p else Set.univ) true).Nonempty ∧
    ¬ (hold (fun _ _ => False) (fun i : Bool => if i then p ∩ q else Set.univ) true).Nonempty := by
  simp only [hold_lean, hold_none]
  exact ⟨by simp, by simpa, by simp [dis.inter_eq]⟩

/-! ## 4. The question a dispute determines: "who is right?" -/
/-- acceptable at `w`: a party all of whose holdings are so at `w` -/
def Right (U : N → N → Prop) (r : N → Set W) : W → N → Prop := fun w i => w ∈ hold U r i
/-- Settled by `s` iff `s` lies within some party's holdings; a party is wrong iff it is an acceptable answer nowhere. -/
theorem who_is_right (U : N → N → Prop) (r : N → Set W) :
    (∀ s, s ∈ mentionSome (Right U r) ↔ ∃ i, s ⊆ hold U r i) ∧
    (∀ i, hold U r i = ∅ ↔ ∀ w, ¬ Right U r w i) ∧
    (Set.univ ∉ mentionSome (Right U r) ↔ ∀ i, hold U r i ≠ Set.univ) := by
  refine ⟨fun s => Iff.rfl, fun i => Set.eq_empty_iff_forall_notMem, ?_⟩
  rw [← not_iff_not, not_not]; push Not
  exact exists_congr fun i => Set.univ_subset_iff
/-- Every acceptability relation arises so: what is derived is acceptability given the situation. -/
theorem every_acceptability (R : W → N → Prop) : Right (fun _ _ => False) (fun i => {w | R w i}) = R := by
  funext w i; unfold Right; rw [hold_none]; rfl
end Uptake

/-! ## 5. Attribution. Sayings `r : I → Set W`, each with an owner; sayings taken back stay on the record -/
section Record
variable {I N W : Type}
/-- Whatever the situation, something `n` has said is not so. -/
def Erred (o : I → N) (r : I → Set W) (n : N) : Prop := ∀ w, ∃ i, o i = n ∧ w ∉ r i

/-- One who says `p` and then, having taken it back, says a rival `q` is coherent at each time and has erred;
two who say them have not: only that one of them has. -/
theorem changed_mind {p q : Set W} (hp : p.Nonempty) (hq : q.Nonempty) (dis : Disjoint p q) :
    let r : Bool → Set W := fun i => if i then p else q
    (∀ i, (r i).Nonempty) ∧ Erred (fun _ : Bool => ()) r () ∧ (∀ n, ¬ Erred (id : Bool → Bool) r n) ∧
      ∀ w, ∃ n : Bool, ∃ i, id i = n ∧ w ∉ r i := by
  have d : ∀ w, ∃ i : Bool, w ∉ (if i then p else q : Set W) := fun w => by
    by_cases h : w ∈ p
    exacts [⟨false, by simpa using Set.disjoint_left.1 dis h⟩, ⟨true, by simpa⟩]
  have ne : ∀ i : Bool, (if i then p else q : Set W).Nonempty := fun i => by cases i <;> simpa
  refine ⟨ne, fun w => (d w).imp fun _ h => ⟨rfl, h⟩, fun n h => ?_, fun w => (d w).imp fun i h => ⟨i, rfl, h⟩⟩
  obtain ⟨w, hw⟩ := ne n
  obtain ⟨i, rfl, k⟩ := h w
  exact k hw

/-- MAIN 8. Pooled sayings do not determine whether anybody erred. -/
theorem pooling_loses : ¬ ∃ F : Set (Set Bool) → Prop, ∀ (o : Bool → Bool) (r : Bool → Set Bool),
    F (Set.range r) ↔ ∃ n, Erred o r n := by
  rintro ⟨F, h⟩
  obtain ⟨-, a, b, -⟩ := changed_mind (p := {true}) (q := {false}) ⟨true, rfl⟩ ⟨false, rfl⟩ (by simp)
  obtain ⟨n, k⟩ := (h id _).1 ((h (fun _ => true) _).2 ⟨true, fun w => (a w).imp fun _ k => ⟨rfl, k.2⟩⟩)
  exact b n k
end Record
end Z1
#print axioms Z1.standard_iff
#print axioms Z1.blind_unique_iff
#print axioms Z1.holds_out_iff
#print axioms Z1.conflict_is_even
#print axioms Z1.contest_is_mutual
#print axioms Z1.contest_separates
#print axioms Z1.forced_out_iff
#print axioms Z1.nothing_forced
#print axioms Z1.two_plans
#print axioms Z1.pattern_pull
#print axioms Z1.blind_iff
#print axioms Z1.pattern_perm
#print axioms Z1.separable_iff
#print axioms Z1.opposite
#print axioms Z1.wrong_blind_fair
#print axioms Z1.sound_iff
#print axioms Z1.two_separable_iff
#print axioms Z1.dispute_tied
#print axioms Z1.outweighed_blind
#print axioms Z1.outweighed_not_both
#print axioms Z1.outweighed_finds
#print axioms Z1.two_against
#print axioms Z1.two_against_unsound
#print axioms Z1.addition_iff
#print axioms Z1.hold_none
#print axioms Z1.hold_sub
#print axioms Z1.hold_mutual
#print axioms Z1.hold_blind
#print axioms Z1.hold_fair
#print axioms Z1.hold_lean
#print axioms Z1.uptake_decides
#print axioms Z1.uptake_not_repetition
#print axioms Z1.who_is_right
#print axioms Z1.every_acceptability
#print axioms Z1.changed_mind
#print axioms Z1.pooling_loses
