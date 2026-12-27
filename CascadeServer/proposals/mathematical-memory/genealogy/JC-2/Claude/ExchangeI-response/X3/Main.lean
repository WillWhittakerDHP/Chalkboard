import L0base
/-! X3. Examination of L0: what `red_iff` needs, and when a coarsest sufficient observation exists. -/
set_option autoImplicit false
open L0
namespace X3
universe u v
variable {S : Type u} {S' A' V W : Type*} {A B : Type v}

/-! ## 1. `red_iff` when "every state" is weakened -/

/-- A family `F` of states detects reductions for every answer type and relation `R` iff it covers every
nonempty cell on which one `R'`-answer is acceptable. -/
theorem red_iff_family (O : S → V) (R' : S' → A' → Prop) (f : S → S') (F : Set (Set S)) :
    (∀ (A : Type u) (_ : Nonempty A) (R : S → A → Prop),
      (∀ Γ ∈ F, Settles R' (f '' Γ) → Via O R Γ) → Red O R R' f) ↔
    ∀ v a', {s | O s = v ∧ R' (f s) a'}.Nonempty →
      ∃ Γ ∈ F, Settles R' (f '' Γ) ∧ {s | O s = v ∧ R' (f s) a'} ⊆ Γ := by
  classical
  constructor
  · intro h v a' ⟨s₀, h₀, h₀'⟩
    obtain ⟨g, hg⟩ := h (Set S) ⟨∅⟩ (fun s K => s ∈ K ∧ K ∈ F ∧ Settles R' (f '' K))
      (fun Γ hΓ hs => ⟨fun _ => Γ, fun s hsΓ => ⟨hsΓ, hΓ, hs⟩⟩)
    refine ⟨g v a', ?_, ?_, ?_⟩
    · have := hg s₀ a' h₀'; rw [h₀] at this; exact this.2.1
    · have := hg s₀ a' h₀'; rw [h₀] at this; exact this.2.2
    · rintro s ⟨rfl, hs⟩; exact (hg s a' hs).1
  · intro h A _ R hR
    have : ∀ v a', ∃ a, ∀ s, O s = v → R' (f s) a' → R s a := by
      intro v a'
      by_cases hne : {s | O s = v ∧ R' (f s) a'}.Nonempty
      · obtain ⟨Γ, hΓ, hs, hsub⟩ := h v a' hne
        obtain ⟨p, hp⟩ := hR Γ hΓ hs
        exact ⟨p v, fun s e hs => e ▸ hp s (hsub ⟨e, hs⟩)⟩
      · exact ⟨Classical.arbitrary A, fun s e hs => (hne ⟨s, e, hs⟩).elim⟩
    choose g hg using this
    exact ⟨g, fun s a' hs => hg _ a' s rfl hs⟩

/-- With finitely many answers, states with at most `|A|` situations already force a reduction. -/
theorem red_iff_small [Fintype A] (O : S → V) (R : S → A → Prop) (R' : S' → A' → Prop) (f : S → S') :
    Red O R R' f ↔ ∀ Γ : Finset S, Γ.card ≤ Fintype.card A → Settles R' (f '' Γ) → Via O R Γ := by
  classical
  refine ⟨fun h Γ _ => (red_iff O R R' f).1 h Γ, fun h => ?_⟩
  have : ∀ v a', ∃ a, ∀ s, O s = v → R' (f s) a' → R s a := by
    intro v a'
    by_contra hc
    push Not at hc
    choose t ht using hc
    obtain ⟨p, hp⟩ := h (Finset.univ.image t) (Finset.card_image_le)
      ⟨a', by rintro _ ⟨s, hs, rfl⟩; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs); exact (ht a).2.1⟩
    have := hp (t (p v)) (by simp)
    rw [(ht _).1] at this
    exact (ht _).2.2 this
  choose g hg using this
  exact ⟨g, fun s a' hs => hg _ a' s rfl hs⟩

/-- The bound `|A|` is exact: "name a situation we are not in" passes on every smaller state. -/
theorem red_small_sharp (n : ℕ) :
    (∀ Γ : Finset (Fin (n+1)), Γ.card < n+1 → Via (fun _ => ()) (fun s a : Fin (n+1) => s ≠ a) Γ) ∧
    ¬ Red (fun _ => ()) (fun s a : Fin (n+1) => s ≠ a) (fun (_ : Fin (n+1)) (_ : Unit) => True) id := by
  refine ⟨fun Γ hΓ => ?_, fun ⟨g, h⟩ => h (g () ()) () trivial rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Γ := by
    by_contra hc
    push Not at hc
    rw [Finset.eq_univ_iff_forall.2 hc] at hΓ
    simp at hΓ
  exact ⟨fun _ => a, fun s hs (e : s = a) => ha (e ▸ Finset.mem_coe.1 hs)⟩

/-- With infinitely many answers finite states do not suffice. -/
theorem red_finite_fails :
    (∀ Γ : Finset ℕ, Via (fun _ => ()) (fun s a : ℕ => s ≤ a) Γ) ∧
    ¬ Red (fun _ => ()) (fun s a : ℕ => s ≤ a) (fun (_ : ℕ) (_ : Unit) => True) id :=
  ⟨fun Γ => ⟨fun _ => Γ.sup id, fun s hs => Finset.le_sup (f := id) hs⟩,
   fun ⟨g, h⟩ => by have : g () () + 1 ≤ g () () := h (g () () + 1) () trivial; omega⟩

/-- Leaving out the empty state costs nothing when there is an answer at all. -/
theorem red_iff_nonempty [Nonempty A] (O : S → V) (R : S → A → Prop) (R' : S' → A' → Prop) (f : S → S') :
    Red O R R' f ↔ ∀ Γ : Set S, Γ.Nonempty → Settles R' (f '' Γ) → Via O R Γ := by
  refine ⟨fun h Γ _ => (red_iff O R R' f).1 h Γ, fun h => (red_iff O R R' f).2 fun Γ hs => ?_⟩
  rcases Γ.eq_empty_or_nonempty with rfl | hne
  exacts [⟨fun _ => Classical.arbitrary A, by simp⟩, h Γ hne hs]
/-- Without one it fails: nothing nonempty is settled, yet there is no translation of answers. -/
theorem red_nonempty_fails :
    (∀ Γ : Set Unit, Γ.Nonempty → Settles (fun (_ _ : Unit) => False) (id '' Γ) →
      Via (fun _ => ()) (fun (_ : Unit) (_ : Empty) => False) Γ) ∧
    ¬ Red (fun _ => ()) (fun (_ : Unit) (_ : Empty) => False) (fun (_ _ : Unit) => False) id :=
  ⟨fun _ ⟨s, hs⟩ ⟨_, h⟩ => (h s ⟨s, hs, rfl⟩).elim, fun ⟨g, _⟩ => (g () ()).elim⟩

/-- They do suffice when answers are compact and each situation accepts a closed set of them. -/
theorem red_iff_compact [TopologicalSpace A] [CompactSpace A] (O : S → V) (R : S → A → Prop)
    (hR : ∀ s, IsClosed {a | R s a}) (R' : S' → A' → Prop) (f : S → S') :
    Red O R R' f ↔ ∀ Γ : Finset S, Settles R' (f '' Γ) → Via O R Γ := by
  classical
  refine ⟨fun h Γ => (red_iff O R R' f).1 h Γ, fun h => ?_⟩
  have : ∀ v a', ∃ a, ∀ s, O s = v → R' (f s) a' → R s a := by
    intro v a'
    let C := {s // O s = v ∧ R' (f s) a'}
    have := isCompact_univ.inter_iInter_nonempty (fun s : C => {a | R s.1 a}) (fun s => hR s.1) (by
      intro u
      obtain ⟨p, hp⟩ := h (u.image Subtype.val)
        ⟨a', by rintro _ ⟨s, hs, rfl⟩; obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs); exact c.2.2⟩
      refine ⟨p v, trivial, Set.mem_iInter₂.2 fun c hc => ?_⟩
      have := hp c.1 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc))
      rw [c.2.1] at this; exact this)
    obtain ⟨a, -, ha⟩ := this
    exact ⟨a, fun s e hs => Set.mem_iInter.1 ha ⟨s, e, hs⟩⟩
  choose g hg using this
  exact ⟨g, fun s a' hs => hg _ a' s rfl hs⟩

/-! ## 2. Coarsest sufficient observations. An observation is taken up to its kernel. -/

/-- The joint question about all futures. -/
def Lasting (act : W → S → S) (R : S → A → Prop) : S → (W → A) → Prop := fun s g => ∀ w, R (act w s) (g w)
/-- Every cell of `e` has a common answer. -/
def Suff (T : S → B → Prop) (e : Setoid S) : Prop := ∀ x, Settles T {y | e x y}
def HasCoarsest (T : S → B → Prop) : Prop := ∃ e, Suff T e ∧ ∀ e', Suff T e' → e' ≤ e
/-- Two situations share an acceptable answer. -/
def Pair (T : S → B → Prop) (s t : S) : Prop := ∃ b, T s b ∧ T t b

/-- `Suff` for the joint question is exactly: the observation answers now and after every act. -/
theorem suff_lasting_iff [Nonempty A] (act : W → S → S) (R : S → A → Prop) (r : S → V) :
    Suff (Lasting act R) (Setoid.ker r) ↔ ∀ w, Via r (fun s => R (act w s)) Set.univ := by
  classical
  constructor
  · intro h w
    choose g hg using h
    refine ⟨fun v => if hv : ∃ x, r x = v then g hv.choose w else Classical.arbitrary A, fun s _ => ?_⟩
    have hv : ∃ x, r x = r s := ⟨s, rfl⟩
    simp only [hv, dite_true]
    exact hg _ s hv.choose_spec w
  · intro h x
    choose p hp using h
    exact ⟨fun w => p w (r x), fun y (hy : r x = r y) w => hy ▸ hp w y trivial⟩

theorem Settles.mono {T : S → B → Prop} {K L : Set S} (h : K ⊆ L) : Settles T L → Settles T K :=
  fun ⟨b, hb⟩ => ⟨b, fun s hs => hb s (h hs)⟩

/-- Gluing one set to a point. -/
def glue (e : Setoid S) (s t : S) : Setoid S where
  r x y := e x y ∨ ((e s x ∨ e t x) ∧ (e s y ∨ e t y))
  iseqv := by
    refine ⟨fun x => .inl (e.refl x), ?_, ?_⟩
    · rintro x y (h | h); exacts [.inl (e.symm h), .inr h.symm]
    · rintro x y z (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
      · exact .inl (e.trans h k)
      · exact .inr ⟨k.imp (e.trans · (e.symm h)) (e.trans · (e.symm h)), k'⟩
      · exact .inr ⟨h, h'.imp (e.trans · k) (e.trans · k)⟩
      · exact .inr ⟨h, k'⟩

theorem suff_glue {T : S → B → Prop} {e : Setoid S} (he : Suff T e) {s t : S}
    (h : Settles T {y | e s y ∨ e t y}) : Suff T (glue e s t) := by
  intro x
  by_cases hx : e s x ∨ e t x
  · refine Settles.mono ?_ h
    rintro y (hy | hy)
    exacts [hx.imp (e.trans · hy) (e.trans · hy), hy.2]
  · refine Settles.mono ?_ (he x)
    rintro y (hy | hy)
    exacts [hy, (hx hy.1).elim]

theorem coarsest_pair {T : S → B → Prop} {e : Setoid S} (he : Suff T e) (hm : ∀ e', Suff T e' → e' ≤ e)
    {s t : S} : e s t ↔ Pair T s t := by
  refine ⟨fun h => let ⟨b, hb⟩ := he s; ⟨b, hb s (e.refl s), hb t h⟩, fun ⟨b, hs, ht⟩ => ?_⟩
  have hbot : Suff T ⊥ := fun x => let ⟨b, hb⟩ := he x; ⟨b, fun y (hy : x = y) => hy ▸ hb x (e.refl x)⟩
  refine hm _ (suff_glue hbot (s := s) (t := t) ⟨b, ?_⟩) (.inr ⟨.inl rfl, .inr rfl⟩)
  rintro y ((rfl : s = y) | (rfl : t = y)) <;> assumption

/-- **Exact condition.** A coarsest sufficient observation exists iff every situation has an answer,
sharing an answer is transitive, and everything sharing an answer with `s` shares one answer. -/
theorem coarsest_iff (T : S → B → Prop) : HasCoarsest T ↔
    (∀ s, ∃ b, T s b) ∧ (∀ s t u, Pair T s t → Pair T t u → Pair T s u) ∧ ∀ s, Settles T {t | Pair T s t} := by
  constructor
  · rintro ⟨e, he, hm⟩
    have k : ∀ s t, e s t ↔ Pair T s t := fun s t => coarsest_pair he hm
    refine ⟨fun s => let ⟨b, hb⟩ := he s; ⟨b, hb s (e.refl s)⟩, fun s t u => ?_, fun s => ?_⟩
    · rw [← k, ← k, ← k]; exact e.trans
    · simpa only [← k] using he s
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨Pair T, fun s => let ⟨b, h⟩ := h0 s; ⟨b, h, h⟩, fun ⟨b, h, k⟩ => ⟨b, k, h⟩, h1 _ _ _⟩, h2, ?_⟩
    intro e' he' x y hxy
    obtain ⟨b, hb⟩ := he' x
    exact ⟨b, hb x (e'.refl x), hb y hxy⟩

/-- The same condition in one clause: everything sharing an answer with `s` shares one answer. -/
theorem coarsest_iff_star (T : S → B → Prop) : HasCoarsest T ↔
    (∀ s, ∃ b, T s b) ∧ ∀ s, Settles T {t | Pair T s t} := by
  rw [coarsest_iff]
  refine and_congr_right fun _ => ⟨And.right, fun h => ⟨fun s t u ⟨b, p, q⟩ k => ?_, h⟩⟩
  obtain ⟨c, hc⟩ := h t
  exact ⟨c, hc s ⟨b, q, p⟩, hc u k⟩

/-- **Meaning.** It exists iff the question is, up to reductions over the identity consulting nothing,
the question "what is the value of `q`?" for some function `q`. -/
theorem coarsest_iff_function (T : S → B → Prop) : HasCoarsest T ↔
    ∃ (Q : Type u) (q : S → Q), Red (fun _ => ()) T (fun s v => q s = v) id ∧
      Red (fun _ => ()) (fun s v => q s = v) T id := by
  constructor
  · rintro ⟨e, he, hm⟩
    have hs : ∀ v : Quotient e, ∃ b, ∀ s, Quotient.mk e s = v → T s b := by
      refine Quotient.ind fun x => ?_
      obtain ⟨b, hb⟩ := he x
      exact ⟨b, fun s h => hb s (e.symm (Quotient.exact h))⟩
    choose p hp using hs
    rcases isEmpty_or_nonempty S with hS | hS
    · rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
      · exact ⟨PEmpty, fun s => hS.elim s, ⟨fun _ v => v.elim, fun s => hS.elim s⟩,
          ⟨fun _ b => hB.elim b, fun s => hS.elim s⟩⟩
      · exact ⟨PUnit, fun _ => ⟨⟩, ⟨fun _ _ => b, fun s => hS.elim s⟩, ⟨fun _ _ => ⟨⟩, fun s => hS.elim s⟩⟩
    · classical
      refine ⟨Quotient e, Quotient.mk e, ⟨fun _ => p, fun s v h => hp v s h⟩,
        ⟨fun _ b => if h : ∃ s, T s b then Quotient.mk e h.choose else Quotient.mk e hS.some, fun s b h => ?_⟩⟩
      have h' : ∃ s, T s b := ⟨s, h⟩
      simp only [h', dite_true]
      exact Quotient.sound ((coarsest_pair he hm).2 ⟨b, h, h'.choose_spec⟩)
  · rintro ⟨Q, q, ⟨p, hp⟩, ⟨k, hk⟩⟩
    refine ⟨Setoid.ker q, fun x => ⟨p () (q x), fun y (hy : q x = q y) => hp y _ hy.symm⟩, ?_⟩
    intro e' he' x y hxy
    obtain ⟨b, hb⟩ := he' x
    exact (hk x b (hb x (e'.refl x))).trans (hk y b (hb y hxy)).symm

/-! ## 3. Action, finite tests, and the two obstructions -/

theorem lasting_total {act : W → S → S} {R : S → A → Prop} (h : ∀ s, ∃ a, R s a) (s : S) :
    ∃ g, Lasting act R s g := ⟨fun w => (h (act w s)).choose, fun w => (h (act w s)).choose_spec⟩

/-- Acting never destroys a coarsest observation: if there is one now, there is one for all futures,
namely the present one read after every act. -/
theorem HasCoarsest.lasting {R : S → A → Prop} (act : W → S → S) (h : HasCoarsest R) :
    HasCoarsest (Lasting act R) := by
  obtain ⟨h0, h1, h2⟩ := (coarsest_iff R).1 h
  have k : ∀ s t, Pair (Lasting act R) s t ↔ ∀ w, Pair R (act w s) (act w t) := fun s t =>
    ⟨fun ⟨g, a, b⟩ w => ⟨g w, a w, b w⟩, fun h => ⟨fun w => (h w).choose,
      fun w => (h w).choose_spec.1, fun w => (h w).choose_spec.2⟩⟩
  refine (coarsest_iff _).2 ⟨lasting_total h0, fun s t u a b => ?_, fun s => ?_⟩
  · rw [k] at *; exact fun w => h1 _ _ _ (a w) (b w)
  · choose g hg using fun w => h2 (act w s)
    exact ⟨g, fun t ht w => hg w _ ((k s t).1 ht w)⟩

theorem exists_critical {T : S → B → Prop} [DecidableEq S] (K : Finset S) (hK : ¬ Settles T (K : Set S)) :
    ∃ L ⊆ K, ¬ Settles T (L : Set S) ∧ ∀ s ∈ L, Settles T (L.erase s : Set S) := by
  induction K using Finset.strongInduction with
  | H K ih =>
    by_cases h : ∀ s ∈ K, Settles T (K.erase s : Set S)
    · exact ⟨K, subset_rfl, hK, h⟩
    · push Not at h
      obtain ⟨s, hs, h⟩ := h
      obtain ⟨L, hL, h'⟩ := ih _ (Finset.erase_ssubset hs) h
      exact ⟨L, hL.trans (Finset.erase_subset _ _), h'⟩

/-- **Finite test.** With finitely many answers, and any set of acts, the obstructions are: a situation
without an answer, an intransitive triple, and a critical set of between 3 and `|A|` situations. -/
theorem lasting_coarsest_iff_finite [Fintype A] [DecidableEq S] (act : W → S → S) (R : S → A → Prop) :
    HasCoarsest (Lasting act R) ↔ (∀ s, ∃ g, Lasting act R s g) ∧
      (∀ s t u, Pair (Lasting act R) s t → Pair (Lasting act R) t u → Pair (Lasting act R) s u) ∧
      ∀ K : Finset S, 3 ≤ K.card → K.card ≤ Fintype.card A →
        (∀ s ∈ K, Settles (Lasting act R) (K.erase s : Set S)) → Settles (Lasting act R) (K : Set S) := by
  classical
  rw [coarsest_iff]
  refine and_congr_right fun h0 => and_congr_right fun h1 => ⟨fun h2 K hK _ hc => ?_, fun h2 s => ?_⟩
  · obtain ⟨s, hs⟩ : K.Nonempty := Finset.card_pos.1 (by omega)
    refine Settles.mono (fun t ht => ?_) (h2 s)
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ K, u ∉ ({s, t} : Finset S) := by
      by_contra hn
      push Not at hn
      have := (Finset.card_le_card (fun u hu => hn u hu)).trans Finset.card_le_two
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
    obtain ⟨b, hb⟩ := hc u hu
    exact ⟨b, hb s (by simp [hs, Ne.symm hu'.1]), hb t (by simpa [Ne.symm hu'.2] using ht)⟩
  · by_contra hbad
    have : ∃ w, ∀ a, ∃ t, Pair (Lasting act R) s t ∧ ¬ R (act w t) a := by
      by_contra hn
      push Not at hn
      choose g hg using hn
      exact hbad ⟨g, fun t ht w => hg w t ht⟩
    obtain ⟨w, hw⟩ := this
    choose t ht ht' using hw
    obtain ⟨L, hL, hLb, hLc⟩ := exists_critical (T := Lasting act R) (Finset.univ.image t) (by
      rintro ⟨g, hg⟩
      exact ht' (g w) (hg _ (by simp) w))
    have hcl : ∀ x ∈ L, Pair (Lasting act R) s x := fun x hx => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hL hx); exact ht a
    refine hLb (h2 L ?_ ((Finset.card_le_card hL).trans Finset.card_image_le) hLc)
    by_contra hlt
    have : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
    rcases this with h | h | h
    · rw [Finset.card_eq_zero] at h; subst h
      exact hLb ⟨(h0 s).choose, by simp⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
      exact hLb ⟨(h0 x).choose, by simpa using (h0 x).choose_spec⟩
    · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 h
      obtain ⟨b, hx, hy⟩ := h1 x s y (let ⟨b, p, q⟩ := hcl x (by simp); ⟨b, q, p⟩) (hcl y (by simp))
      exact hLb ⟨b, by simp [hx, hy]⟩

/-- L1's hollow question: name a situation we are not in. -/
def hollow (α : Type*) : α → α → Prop := fun s a => s ≠ a
theorem hollow_settles {α : Type*} {K : Set α} : Settles (hollow α) K ↔ K ≠ Set.univ := by
  rw [Set.ne_univ_iff_exists_notMem]
  exact ⟨fun ⟨a, h⟩ => ⟨a, fun ha => h a ha rfl⟩, fun ⟨a, h⟩ => ⟨a, fun s hs e => h (e ▸ hs)⟩⟩
theorem hollow_pair (n : ℕ) (s t : Fin (n+3)) : Pair (hollow _) s t := by
  obtain ⟨b, hb⟩ : ∃ b, b ∉ ({s, t} : Finset (Fin (n+3))) := by
    by_contra hn
    push Not at hn
    have := (Finset.card_le_card (fun u (_ : u ∈ Finset.univ) => hn u)).trans Finset.card_le_two
    simp at this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact ⟨b, Ne.symm hb.1, Ne.symm hb.2⟩
/-- The bound `|A|` is exact for every size: only the full set of `n+3` situations is an obstruction. -/
theorem hollow_no_coarsest (n : ℕ) : ¬ HasCoarsest (hollow (Fin (n+3))) ∧
    ∀ K : Set (Fin (n+3)), K ≠ Set.univ → Settles (hollow _) K := by
  refine ⟨fun h => ?_, fun K => hollow_settles.2⟩
  refine hollow_settles.1 (((coarsest_iff _).1 h).2.2 0) (Set.eq_univ_of_forall fun t => hollow_pair n 0 t)

/-- Two situations never suffice for a counterexample. -/
theorem small_has_coarsest [Fintype S] (hS : Fintype.card S ≤ 2) (T : S → B → Prop) (h0 : ∀ s, ∃ b, T s b) :
    HasCoarsest T := by
  classical
  have h3 : ∀ s t u : S, s = t ∨ t = u ∨ s = u := by
    intro s t u
    by_contra hn
    push Not at hn
    have := Finset.card_le_univ ({s, t, u} : Finset S)
    rw [Finset.card_eq_three.2 ⟨s, t, u, hn.1, hn.2.2, hn.2.1, rfl⟩] at this
    omega
  refine (coarsest_iff T).2 ⟨h0, fun s t u h k => ?_, fun s => ?_⟩
  · rcases h3 s t u with rfl | rfl | rfl
    exacts [k, h, let ⟨b, p, _⟩ := h; ⟨b, p, p⟩]
  · by_cases h : ∃ t, t ≠ s ∧ Pair T s t
    · obtain ⟨t, hts, b, hb, hb'⟩ := h
      refine ⟨b, fun u _ => ?_⟩
      rcases h3 s t u with h | rfl | rfl
      exacts [(hts h.symm).elim, hb', hb]
    · push Not at h
      obtain ⟨b, hb⟩ := h0 s
      exact ⟨b, fun t ht => by by_cases e : t = s; exacts [e ▸ hb, (h t e ht).elim]⟩

/-- The three-situation path: 0 accepts only `false`, 2 only `true`, 1 both. -/
def path (s : Fin 3) (a : Bool) : Prop := s = 1 ∨ (s = 0 ∧ a = false) ∨ (s = 2 ∧ a = true)
theorem path_no_coarsest : ¬ HasCoarsest path := by
  intro h
  have := ((coarsest_iff _).1 h).2.1 0 1 2 ⟨false, by simp [path], by simp [path]⟩ ⟨true, by simp [path], by simp [path]⟩
  obtain ⟨b, h1, h2⟩ := this
  cases b <;> simp [path] at h1 h2
/-- Invariants monotone under reductions cannot see this obstruction: the path is equivalent, along
other maps than the identity, to the question "which of two?", which has a coarsest observation. -/
theorem path_equiv_two : (∃ f, Red (fun _ => ()) path (fun s a : Bool => s = a) f) ∧
    (∃ f, Red (fun _ => ()) (fun s a : Bool => s = a) path f) ∧ HasCoarsest (fun s a : Bool => s = a) := by
  refine ⟨⟨fun s => decide (s = 2), fun _ a => a, ?_⟩, ⟨fun b => if b then 2 else 0, fun _ a => a, ?_⟩,
    small_has_coarsest (by simp) _ fun s => ⟨s, rfl⟩⟩
  · rintro s a rfl; fin_cases s <;> simp [path]
  · intro s a; cases s <;> cases a <;> simp [path]

/-- Acting can create a coarsest observation where the present question has none. -/
def push : Fin 3 → Fin 3 := ![0, 0, 1]
def path' (s : Fin 3) (a : Bool) : Prop := s = 2 ∨ (s = 0 ∧ a = false) ∨ (s = 1 ∧ a = true)
theorem act_creates : ¬ HasCoarsest path' ∧ HasCoarsest (Lasting (fun n : ℕ => push^[n]) path') := by
  constructor
  · intro h
    obtain ⟨b, h1, h2⟩ := ((coarsest_iff _).1 h).2.1 0 2 1 ⟨false, by simp [path'], by simp [path']⟩
      ⟨true, by simp [path'], by simp [path']⟩
    cases b <;> simp [path'] at h1 h2
  · have h0 : ∀ s, ∃ a, path' s a := by
      intro s; fin_cases s
      exacts [⟨false, by simp [path']⟩, ⟨true, by simp [path']⟩, ⟨true, by simp [path']⟩]
    have k : ∀ s t, Pair (Lasting (fun n : ℕ => push^[n]) path') s t → s = t := by
      rintro s t ⟨g, h1, h2⟩
      have a0 := h1 0; have b0 := h2 0; have a1 := h1 1; have b1 := h2 1
      generalize g 0 = x at *; generalize g 1 = y at *
      fin_cases s <;> fin_cases t <;> cases x <;> cases y <;> simp [path', push] at a0 b0 a1 b1 ⊢
    refine (coarsest_iff _).2 ⟨lasting_total h0, fun s t u h h' => k s t h ▸ h', fun s => ?_⟩
    obtain ⟨g, hg⟩ := lasting_total (act := fun n : ℕ => push^[n]) h0 s
    exact ⟨g, fun t ht => k s t ht ▸ hg⟩

/-- With infinitely many answers there may be not even a maximal sufficient observation. -/
theorem no_maximal : ∀ e : Setoid ℕ, Suff (fun s a : ℕ => s ≤ a) e →
    ∃ e', Suff (fun s a : ℕ => s ≤ a) e' ∧ e < e' := by
  intro e he
  obtain ⟨a, ha⟩ := he 0
  obtain ⟨b, hb⟩ := he (a+1)
  refine ⟨glue e 0 (a+1), suff_glue he ⟨max a b, ?_⟩, lt_of_le_not_ge (fun x y h => .inl h) fun h => ?_⟩
  · rintro y (hy | hy)
    exacts [le_max_of_le_left (ha y hy), le_max_of_le_right (hb y hy)]
  · have := ha (a+1) (h (.inr ⟨.inl (e.refl 0), .inr (e.refl _)⟩)); omega

/-! ## 4. Observations that update themselves -/
def Inv (act : W → S → S) (e : Setoid S) : Prop := ∀ w s t, e s t → e (act w s) (act w t)

/-- For a monoid of acts a coarsest sufficient observation, when it exists, updates itself. -/
theorem coarsest_inv [Monoid W] [MulAction W S] {R : S → A → Prop} {e : Setoid S}
    (he : Suff (Lasting (fun (w : W) (s : S) => w • s) R) e)
    (hm : ∀ e', Suff (Lasting (fun (w : W) (s : S) => w • s) R) e' → e' ≤ e) :
    Inv (fun (w : W) (s : S) => w • s) e := by
  intro w s t h
  obtain ⟨g, h1, h2⟩ := (coarsest_pair he hm).1 h
  refine (coarsest_pair he hm).2 ⟨fun v => g (v * w), fun v => ?_, fun v => ?_⟩
  · simpa [mul_smul] using h1 (v * w)
  · simpa [mul_smul] using h2 (v * w)

/-- **Separation.** Rotate `p` situations, `p ≥ 3` prime, and ask for one we are not in. Two values
observed once suffice for ever, no coarsest observation exists, and the only sufficient observation
that updates itself distinguishes all `p` situations. -/
theorem rotation (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    let T := Lasting (fun w s : ZMod p => w + s) (hollow (ZMod p))
    (∃ r : ZMod p → Bool, Suff T (Setoid.ker r)) ∧ ¬ HasCoarsest T ∧
      ∀ e, Suff T e → Inv (fun w s : ZMod p => w + s) e → e = ⊥ := by
  intro T
  have hT : ∀ {K : Set (ZMod p)}, (∃ m, m ∉ K) → Settles T K := fun ⟨m, hm⟩ =>
    ⟨fun w => w + m, fun s hs w e => hm (add_left_cancel e ▸ hs)⟩
  have hU : ¬ Settles T Set.univ := fun ⟨g, hg⟩ => hg (g 0) trivial 0 (zero_add _)
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  refine ⟨⟨fun s => decide (s = 0), fun x => hT ?_⟩, fun h => ?_, fun e he hi => ?_⟩
  · by_cases hx : x = 0
    · exact ⟨1, fun h => by simp [hx] at h⟩
    · exact ⟨0, fun h => by simp [hx] at h⟩
  · refine hU (Settles.mono (fun t _ => ?_) (((coarsest_iff _).1 h).2.2 0))
    have : Settles T {0, t} := hT (by
      by_contra hn
      push Not at hn
      have h2 := (Finset.card_le_card (s := Finset.univ) (t := ({0, t} : Finset (ZMod p)))
        (fun u _ => by simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] using hn u)).trans Finset.card_le_two
      rw [Finset.card_univ, ZMod.card] at h2; omega)
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb 0 (by simp), hb t (by simp)⟩
  · refine le_antisymm (fun x y hxy => ?_) bot_le
    by_contra hne
    have hne : y - x ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
    have step : ∀ n : ℕ, e x (x + n * (y - x)) := by
      intro n
      induction n with
      | zero => simpa using e.refl x
      | succ n ih =>
        have := hi (n * (y - x)) x y hxy
        refine e.trans ih ?_
        convert this using 1 <;> push_cast <;> ring
    refine hU (Settles.mono (fun z _ => ?_) (he x))
    have := step ((z - x) / (y - x)).val
    rw [ZMod.natCast_val, ZMod.cast_id', id, div_mul_cancel₀ _ hne] at this
    simpa using this

/-! ## 5. Link with L1: the least number of observed values is L1's rank of the joint question -/
theorem values_iff [Nonempty B] (T : S → B → Prop) (n : ℕ) :
    (∃ r : S → Fin n, Suff T (Setoid.ker r)) ↔
      ∃ f : S → Fin n, Red (fun _ => ()) T (fun i j : Fin n => i = j) f := by
  classical
  constructor
  · rintro ⟨r, h⟩
    choose g hg using h
    refine ⟨r, fun _ v => if hv : ∃ x, r x = v then g hv.choose else Classical.arbitrary B, ?_⟩
    rintro s _ rfl
    have hv : ∃ x, r x = r s := ⟨s, rfl⟩
    simp only [hv, dite_true]
    exact hg _ s hv.choose_spec
  · rintro ⟨f, g, h⟩
    exact ⟨f, fun x => ⟨g () (f x), fun y hy => h y _ hy.symm⟩⟩
end X3
#print axioms X3.red_iff_family
#print axioms X3.red_iff_small
#print axioms X3.red_small_sharp
#print axioms X3.red_finite_fails
#print axioms X3.red_iff_compact
#print axioms X3.suff_lasting_iff
#print axioms X3.coarsest_iff
#print axioms X3.coarsest_iff_star
#print axioms X3.red_iff_nonempty
#print axioms X3.red_nonempty_fails
#print axioms X3.coarsest_iff_function
#print axioms X3.HasCoarsest.lasting
#print axioms X3.lasting_coarsest_iff_finite
#print axioms X3.hollow_no_coarsest
#print axioms X3.small_has_coarsest
#print axioms X3.path_no_coarsest
#print axioms X3.path_equiv_two
#print axioms X3.act_creates
#print axioms X3.no_maximal
#print axioms X3.coarsest_inv
#print axioms X3.rotation
#print axioms X3.values_iff
