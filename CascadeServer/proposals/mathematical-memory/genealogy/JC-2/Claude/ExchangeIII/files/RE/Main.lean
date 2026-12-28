import Lists

/-!
# Never lost: a local property, and one list for all

`Safe T I Γ`: whatever has been done and read, the goal `I` can still be reached.  For exact acts and a goal that lasts and
is seen on parts of at most `k` situations, `Safe` is itself seen on parts of at most `k` situations (finite `Γ`), and then
one fixed list settles all of `Γ`; its length need only grow like `log |Γ|`.  Each hypothesis is needed, for every `k`.
-/

set_option autoImplicit false

namespace Acts

variable {X E O Z : Type*}

/-- What is possible after the acts and readings `h`. -/
def state (T : Act X E O) (h : List (E × O)) (Γ : Set X) : Set X := h.foldl (fun Δ p => post T p.1 p.2 Δ) Γ

/-- Once settled, settled whatever is done next. -/
def Lasts (T : Act X E O) (I : Set (Set X)) : Prop := ∀ Γ ∈ I, ∀ e o, post T e o Γ ∈ I

/-- `I` is seen on parts of at most `k` situations. -/
def Local (k : ℕ) (I : Set (Set X)) : Prop :=
  ∀ Γ : Set X, (∀ P : Finset X, (P : Set X) ⊆ Γ → P.card ≤ k → (P : Set X) ∈ I) → Γ ∈ I

/-- Whatever has been done and read, `I` can still be reached. -/
def Safe (T : Act X E O) (I : Set (Set X)) (Γ : Set X) : Prop := ∀ h, Win T I (state T h Γ)

/-- The list `w`, done without choosing, ends in `I` whatever is read. -/
def Settles (T : Act X E O) (I : Set (Set X)) (w : List E) (Γ : Set X) : Prop :=
  ∀ h : List (E × O), h.map Prod.fst = w → state T h Γ ∈ I

section general
variable {T : Act X E O} {I : Set (Set X)}

@[simp] theorem state_nil (Γ : Set X) : state T [] Γ = Γ := rfl
@[simp] theorem state_cons (p : E × O) (h : List (E × O)) (Γ : Set X) :
    state T (p :: h) Γ = state T h (post T p.1 p.2 Γ) := rfl
theorem state_append (h h' : List (E × O)) (Γ : Set X) : state T (h ++ h') Γ = state T h' (state T h Γ) := by
  simp [state, List.foldl_append]

theorem state_mono (h : List (E × O)) {Γ Δ : Set X} (hs : Δ ⊆ Γ) : state T h Δ ⊆ state T h Γ := by
  induction h generalizing Γ Δ with
  | nil => exact hs
  | cons p h ih => exact ih (post_mono T _ _ hs)

theorem Lasts.state (hL : Lasts T I) (h : List (E × O)) {Γ : Set X} (hΓ : Γ ∈ I) : Acts.state T h Γ ∈ I := by
  induction h generalizing Γ with
  | nil => exact hΓ
  | cons p h ih => exact ih (hL _ hΓ _ _)

/-- `Safe` itself lasts. -/
theorem safe_lasts (T : Act X E O) (I : Set (Set X)) : Lasts T {Γ | Safe T I Γ} :=
  fun _ hΓ e o h => hΓ ((e, o) :: h)

theorem win_restrict (hI : Down I) {Γ Δ : Set X} (hs : Δ ⊆ Γ) (h : Win T I Γ) : Win T I Δ := by
  induction h generalizing Δ with
  | goal h => exact .goal (hI hs h)
  | step U hU _ ih =>
    obtain ⟨e, he, ho, rfl⟩ := hU
    refine .step _ ⟨e, he, fun x hx => ho x (hs hx), rfl⟩ ?_
    rintro _ ⟨o, rfl⟩
    exact ih _ ⟨o, rfl⟩ (post_mono T e o hs)

theorem safe_down (hI : Down I) : Down {Γ | Safe T I Γ} :=
  fun _ _ hs h l => win_restrict hI (state_mono l hs) (h l)

/-- Each situation possible after `h` comes from one before. -/
theorem state_preimage (h : List (E × O)) (Γ : Set X) (Q : Finset X) (hQ : (Q : Set X) ⊆ state T h Γ) :
    ∃ P : Finset X, (P : Set X) ⊆ Γ ∧ P.card ≤ Q.card ∧ (Q : Set X) ⊆ state T h P := by
  classical
  have one : ∀ (h : List (E × O)) (Γ : Set X), ∀ z ∈ state T h Γ, ∃ x ∈ Γ, z ∈ state T h {x} := by
    intro h
    induction h with
    | nil => exact fun Γ z hz => ⟨z, hz, rfl⟩
    | cons p h ih =>
      intro Γ z hz
      obtain ⟨y, ⟨x, hx, hy⟩, h'⟩ := ih _ z hz
      exact ⟨x, hx, state_mono h (Set.singleton_subset_iff.2 (show y ∈ post T p.1 p.2 {x} from ⟨x, rfl, hy⟩)) h'⟩
  choose! g hg hs using fun z (hz : z ∈ Q) => one h Γ z (hQ hz)
  refine ⟨Q.image g, by intro x; simp only [Finset.coe_image]; rintro ⟨z, hz, rfl⟩; exact hg z hz,
    Finset.card_image_le, fun z hz => state_mono h ?_ (hs z hz)⟩
  exact Set.singleton_subset_iff.2 (by simpa using ⟨z, hz, rfl⟩)

/-- **Never lost is local.**  Acts of any kind (several readings, several effects) that are nowhere blocked; a goal that
lasts and is seen on parts of at most `k` situations; finitely many starts.  Then `Γ` is never lost iff no part of at most
`k` situations is. -/
theorem safe_local (hT : ∀ e, Open T e Set.univ) (hI : Down I) (hL : Lasts T I) {k : ℕ} (hloc : Local k I)
    (Γ : Finset X) :
    Safe T I (Γ : Set X) ↔ ∀ P ⊆ Γ, P.card ≤ k → Safe T I (P : Set X) := by
  classical
  refine ⟨fun H P hP _ => safe_down hI (Finset.coe_subset.2 hP) H, fun H => ?_⟩
  have key : ∀ L : List (Finset X), (∀ P ∈ L, P ⊆ Γ ∧ P.card ≤ k) → ∀ h,
      (∀ P ⊆ Γ, P.card ≤ k → P ∈ L ∨ state T h (P : Set X) ∈ I) → Win T I (state T h (Γ : Set X)) := by
    intro L
    induction L with
    | nil =>
      intro _ h hd
      refine .goal (hloc _ fun Q hQ hk => ?_)
      obtain ⟨P, hP, hc, hs⟩ := state_preimage h Γ Q hQ
      exact hI hs ((hd P (Finset.coe_subset.1 hP) (hc.trans hk)).resolve_left (by simp))
    | cons P L ih =>
      intro hP h hd
      have hw := H P (hP P (by simp)).1 (hP P (by simp)).2 h
      generalize hS : state T h (P : Set X) = S at hw
      induction hw generalizing h with
      | goal hg =>
        refine ih (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)) h fun Q hQ hk => ?_
        rcases hd Q hQ hk with h' | h'
        · rcases List.mem_cons.1 h' with rfl | h'
          · exact .inr (hS ▸ hg)
          · exact .inl h'
        · exact .inr h'
      | step U hU _ ih' =>
        obtain ⟨e, -, -, rfl⟩ := hU
        refine .step _ ⟨e, trivial, fun x _ => hT e x trivial, rfl⟩ ?_
        rintro _ ⟨o, rfl⟩
        have := ih' _ ⟨o, rfl⟩ (h ++ [(e, o)])
          (fun Q hQ hk => (hd Q hQ hk).imp_right fun h' => by rw [state_append]; exact hL _ h' _ _)
          (by rw [state_append, hS]; rfl)
        rwa [state_append] at this
  exact fun h => key (Γ.powerset.filter fun P => P.card ≤ k).toList (by simp) h fun P hP hk => .inl (by simp [hP, hk])

end general

section exact
variable {read : E → X → O} {eff : E → X → X} {I : Set (Set X)}

theorem mem_state {h : List (E × O)} {Γ : Set X} {z : X} : z ∈ state (exact read eff) h Γ ↔
    ∃ x ∈ Γ, readings read eff (h.map Prod.fst) x = h.map Prod.snd ∧ after eff (h.map Prod.fst) x = z := by
  induction h generalizing Γ with
  | nil => simp [readings]
  | cons p h ih =>
    rw [state_cons, ih]
    constructor
    · rintro ⟨_, ⟨x, hx, h1, rfl⟩, h2, h3⟩
      exact ⟨x, hx, by simp [readings, h1, h2], h3⟩
    · rintro ⟨x, hx, h1, h2⟩
      simp only [List.map_cons, readings, List.cons.injEq] at h1
      exact ⟨_, ⟨x, hx, h1.1, rfl⟩, h1.2, h2⟩

theorem state_eq_image {h : List (E × O)} {P : Set X}
    (hs : ∀ x ∈ P, readings read eff (h.map Prod.fst) x = h.map Prod.snd) :
    state (exact read eff) h P = after eff (h.map Prod.fst) '' P :=
  Set.ext fun _ => mem_state.trans ⟨fun ⟨x, hx, _, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, hs x hx, h⟩⟩

/-- The acts and readings of `w` at `x`. -/
theorem exists_run (w : List E) (x : X) :
    ∃ h : List (E × O), h.map Prod.fst = w ∧ h.map Prod.snd = readings read eff w x :=
  ⟨w.zip (readings read eff w x), List.map_fst_zip (length_readings w x).ge, List.map_snd_zip (length_readings w x).le⟩

/-- A fixed list that settles is in particular a plan. -/
theorem Settles.winIn : ∀ {w : List E} {Γ : Set X}, Settles (exact read eff) I w Γ →
    WinIn (exact read eff) Set.univ I w.length Γ
  | [], _, h => h [] rfl
  | e :: _, _, h => winIn_succ.2 (.inr ⟨e, trivial, exact_open _ _ _ _, fun o =>
      Settles.winIn fun l hl => h ((e, o) :: l) (by simp [hl])⟩)

/-- `w` splits `P`, or brings it to the goal. -/
def Dealt (read : E → X → O) (eff : E → X → X) (I : Set (Set X)) (w : List E) (P : Set X) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, readings read eff w x = readings read eff w y) → after eff w '' P ∈ I

theorem Dealt.append (hL : Lasts (exact read eff) I) (h0 : ∅ ∈ I) {v : List E} {P : Set X} (h : Dealt read eff I v P)
    (w : List E) : Dealt read eff I (v ++ w) P := by
  intro hs
  obtain rfl | ⟨x, hx⟩ := P.eq_empty_or_nonempty
  · simpa using h0
  have h1 := h fun x hx y hy => (readings_append_inj (hs x hx y hy)).1
  obtain ⟨l, hl, hl'⟩ := exists_run (read := read) (eff := eff) w (after eff v x)
  have := hL.state l h1
  rw [state_eq_image, hl, Set.image_image] at this
  · simpa only [after_append] using this
  · rintro _ ⟨y, hy, rfl⟩
    rw [hl, hl']; exact (readings_append_inj (hs y hy x hx)).2

/-- Dealing later with what an unsplit part has become. -/
theorem Dealt.after {w v : List E} {P : Set X}
    (h : (∀ x ∈ P, ∀ y ∈ P, readings read eff w x = readings read eff w y) → Dealt read eff I v (after eff w '' P)) :
    Dealt read eff I (w ++ v) P := by
  intro hs
  have := h (fun x hx y hy => (readings_append_inj (hs x hx y hy)).1) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (readings_append_inj (hs x hx y hy)).2)
  rw [Set.image_image] at this
  simpa only [after_append] using this

theorem dealt_cons (h0 : ∅ ∈ I) {e : E} {P : Set X} (n : ℕ) (hn : ∀ o, ∃ v : List E, v.length ≤ n ∧ Dealt read eff I v (post (exact read eff) e o P)) :
    ∃ v : List E, v.length ≤ n + 1 ∧ Dealt read eff I v P := by
  by_cases hs : ∀ x ∈ P, ∀ y ∈ P, read e x = read e y
  · obtain rfl | ⟨x, hx⟩ := P.eq_empty_or_nonempty
    · exact ⟨[], by simp, fun _ => by simpa using h0⟩
    obtain ⟨v, hv, hd⟩ := hn (read e x)
    refine ⟨[e] ++ v, by simp; omega, Dealt.after fun _ => ?_⟩
    have : post (exact read eff) e (read e x) P = Acts.after eff [e] '' P :=
      Set.ext fun _ => ⟨fun ⟨y, hy, _, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, hs y hy x hx, h⟩⟩
    rwa [← this]
  · refine ⟨[e], by simp, fun h => (hs fun x hx y hy => ?_).elim⟩
    simpa [readings] using h x hx y hy

/-- Where a plan wins, a list no longer than the plan splits or wins: follow the plan while nothing is told apart. -/
theorem dealt_of_winIn (h0 : ∅ ∈ I) : ∀ {n : ℕ} {P : Set X}, WinIn (exact read eff) Set.univ I n P →
    ∃ v : List E, v.length ≤ n ∧ Dealt read eff I v P
  | 0, P, h => ⟨[], le_rfl, fun _ => (Set.image_id P).symm ▸ (h : P ∈ I)⟩
  | n + 1, P, h => by
    rcases winIn_succ.1 h with h | ⟨e, -, -, h⟩
    · exact ⟨[], by simp, fun _ => (Set.image_id P).symm ▸ h⟩
    · exact dealt_cons h0 n fun o => dealt_of_winIn h0 (h o)

/-- On a finite part a win has a number of steps, as only finitely many readings occur. -/
theorem winIn_of_win (h0 : ∅ ∈ I) {P : Set X} (hP : P.Finite) (h : Win (exact read eff) I P) :
    ∃ n, WinIn (exact read eff) Set.univ I n P := by
  induction h with
  | goal h => exact ⟨0, h⟩
  | @step P U hU _ ih =>
    obtain ⟨e, he, ho, rfl⟩ := hU
    have hf (o) : (post (exact read eff) e o P).Finite :=
      (hP.image (eff e)).subset (by rintro _ ⟨x, hx, -, h⟩; exact ⟨x, hx, h⟩)
    choose f hf' using fun o => ih _ ⟨o, rfl⟩ (hf o)
    obtain ⟨N, hN⟩ := ((hP.image (read e)).image f).bddAbove
    refine ⟨N + 1, winIn_succ.2 (.inr ⟨e, he, ho, fun o => ?_⟩)⟩
    by_cases hx : ∃ x ∈ P, read e x = o
    · obtain ⟨x, hx, rfl⟩ := hx
      exact (hf' _).mono_left (hN ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · refine CovIn.now ?_ _
      convert h0
      exact Set.eq_empty_of_forall_notMem fun _ ⟨x, hx', h, _⟩ => hx ⟨x, hx', h⟩

/-- If `w` deals with every small part, it settles the whole. -/
theorem settles_of_dealt {k : ℕ} (hloc : Local k I) {Γ : Set X} {w : List E}
    (h : ∀ P : Finset X, (P : Set X) ⊆ Γ → P.card ≤ k → Dealt read eff I w P) : Settles (exact read eff) I w Γ := by
  classical
  rintro l rfl
  refine hloc _ fun Q hQ hk => ?_
  choose! g hg h1 h2 using fun z (hz : z ∈ Q) => mem_state.1 (hQ hz)
  have hd := h (Q.image g) (by intro x; simp only [Finset.coe_image]; rintro ⟨z, hz, rfl⟩; exact hg z hz)
    (Finset.card_image_le.trans hk) (by
      simp only [Finset.coe_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [h1 x hx, h1 y hy])
  rw [Finset.coe_image, Set.image_image, Set.image_congr (g := id) fun z hz => h2 z hz, Set.image_id] at hd
  exact hd

/-- The parts of at most `k` elements. -/
def parts [DecidableEq X] (k : ℕ) (Γ : Finset X) : Finset (Finset X) := Γ.powerset.filter fun P => P.card ≤ k

theorem card_parts_le [DecidableEq X] (k : ℕ) (Γ : Finset X) : (parts k Γ).card ≤ (Γ.card + 1) ^ k := by
  classical
  let f : (Fin k → Option Γ) → Finset X := fun g => Finset.univ.biUnion fun i => ((g i).map Subtype.val).toFinset
  have : parts k Γ ⊆ Finset.univ.image f := by
    intro P hP
    obtain ⟨hP, hk⟩ := Finset.mem_filter.1 hP
    rw [Finset.mem_powerset] at hP
    let e := P.equivFin
    refine Finset.mem_image.2 ⟨fun i => if h : i.1 < P.card then some ⟨(e.symm ⟨i, h⟩).1, hP (e.symm ⟨i, h⟩).2⟩ else none,
      Finset.mem_univ _, ?_⟩
    ext x
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def, Option.map_eq_some_iff]
    constructor
    · rintro ⟨i, a, ha, rfl⟩
      split_ifs at ha with h
      obtain rfl := Option.some.inj ha
      exact (e.symm ⟨i, h⟩).2
    · intro hx
      exact ⟨⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).2.trans_le hk⟩, ⟨x, hP hx⟩, by simp, rfl⟩
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
  simp

/-- What the hypothesis on small parts gives after a list has been done. -/
theorem dealt_later (h0 : ∅ ∈ I) {P : Set X} {n : ℕ}
    (H : ∀ h, WinIn (exact read eff) Set.univ I n (state (exact read eff) h P)) (w : List E) :
    ∃ v : List E, v.length ≤ n ∧ Dealt read eff I (w ++ v) P := by
  obtain rfl | ⟨x, hx⟩ := P.eq_empty_or_nonempty
  · exact ⟨[], by simp, fun _ => by simpa using h0⟩
  obtain ⟨l, hl, hl'⟩ := exists_run (read := read) (eff := eff) w x
  by_cases hs : ∀ x ∈ P, ∀ y ∈ P, readings read eff w x = readings read eff w y
  · obtain ⟨v, hv, hd⟩ := dealt_of_winIn h0 (H l)
    refine ⟨v, hv, Dealt.after fun _ => ?_⟩
    rwa [state_eq_image, hl] at hd
    intro y hy; rw [hl, hl']; exact hs y hy x hx
  · exact ⟨[], by simp, fun h => (hs (by simpa using h)).elim⟩

/-- **One list for all, from plans for small parts.**  No closed family and no bound on `X`, `E`, `O` is asked for. -/
theorem exists_settles (hL : Lasts (exact read eff) I) (h0 : ∅ ∈ I) {k : ℕ} (hloc : Local k I) (Γ : Finset X)
    (H : ∀ P ⊆ Γ, P.card ≤ k → Safe (exact read eff) I P) : ∃ w, Settles (exact read eff) I w (Γ : Set X) := by
  classical
  have key : ∀ L : List (Finset X), (∀ P ∈ L, P ⊆ Γ ∧ P.card ≤ k) → ∃ w : List E, ∀ P ∈ L, Dealt read eff I w P := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], by simp⟩
    | cons P L ih =>
      intro hP
      obtain ⟨w, hw⟩ := ih fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)
      have hP := hP P (by simp)
      have : ∃ v, Dealt read eff I (w ++ v) P := by
        obtain hP0 | ⟨x, hx⟩ := (P : Set X).eq_empty_or_nonempty
        · exact ⟨[], fun _ => by simpa [hP0] using h0⟩
        obtain ⟨l, hl, hl'⟩ := exists_run (read := read) (eff := eff) w x
        by_cases hs : ∀ x ∈ (P : Set X), ∀ y ∈ (P : Set X), readings read eff w x = readings read eff w y
        · have he : state (exact read eff) l (P : Set X) = after eff w '' P := by
            rw [state_eq_image, hl]
            intro y hy; rw [hl, hl']; exact hs y hy x hx
          have hwin := H P hP.1 hP.2 l
          rw [he] at hwin
          obtain ⟨n, hn⟩ := winIn_of_win h0 (P.finite_toSet.image _) hwin
          obtain ⟨v, -, hd⟩ := dealt_of_winIn h0 hn
          exact ⟨v, Dealt.after fun _ => hd⟩
        · exact ⟨[], fun h => (hs (by simpa using h)).elim⟩
      obtain ⟨v, hv⟩ := this
      exact ⟨w ++ v, List.forall_mem_cons.2 ⟨hv, fun Q hQ => (hw Q hQ).append hL h0 v⟩⟩
  obtain ⟨w, hw⟩ := key (parts k Γ).toList fun P hP => by simpa [parts] using hP
  exact ⟨w, settles_of_dealt hloc fun P hP hk => hw P (by simpa [parts] using ⟨Finset.coe_subset.1 hP, hk⟩)⟩

/-- With any number of acts at hand, `N` acts for each small part are enough. -/
theorem exists_settles_card [DecidableEq X] (hL : Lasts (exact read eff) I) (h0 : ∅ ∈ I) {k N : ℕ} (hloc : Local k I)
    (Γ : Finset X)
    (H : ∀ P ⊆ Γ, P.card ≤ k → ∀ h, WinIn (exact read eff) Set.univ I N (state (exact read eff) h (P : Set X))) :
    ∃ w : List E, w.length ≤ N * (parts k Γ).card ∧ Settles (exact read eff) I w (Γ : Set X) := by
  have key : ∀ L : List (Finset X), (∀ P ∈ L, P ⊆ Γ ∧ P.card ≤ k) →
      ∃ w : List E, w.length ≤ N * L.length ∧ ∀ P ∈ L, Dealt read eff I w P := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], by simp, by simp⟩
    | cons P L ih =>
      intro hP
      obtain ⟨w, hl, hw⟩ := ih fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)
      have hP := hP P (by simp)
      obtain ⟨v, hv, hd⟩ := dealt_later (read := read) (eff := eff) h0 (H P hP.1 hP.2) w
      exact ⟨w ++ v, by rw [List.length_append, List.length_cons, Nat.mul_succ]; omega,
        List.forall_mem_cons.2 ⟨hd, fun Q hQ => (hw Q hQ).append hL h0 v⟩⟩
  obtain ⟨w, hl, hw⟩ := key (parts k Γ).toList fun P hP => by simpa [parts] using hP
  exact ⟨w, by simpa using hl,
    settles_of_dealt hloc fun P hP hk => hw P (by simpa [parts] using ⟨Finset.coe_subset.1 hP, hk⟩)⟩

/-- **Never lost, for exact acts: one list.**  For exact acts, a lasting goal seen on `k` situations and finite `Γ`: `Γ` is never lost iff no
part of at most `k` situations is ever lost, iff after any history some fixed list still settles all that is possible. -/
theorem safe_iff (hI : Down I) (hL : Lasts (exact read eff) I) (h0 : ∅ ∈ I) {k : ℕ} (hloc : Local k I) (Γ : Finset X) :
    (Safe (exact read eff) I (Γ : Set X) ↔ ∀ P ⊆ Γ, P.card ≤ k → Safe (exact read eff) I (P : Set X)) ∧
    (Safe (exact read eff) I (Γ : Set X) ↔ ∀ h, ∃ w, Settles (exact read eff) I w (state (exact read eff) h (Γ : Set X))) := by
  classical
  have h1 : (∀ P ⊆ Γ, P.card ≤ k → Safe (exact read eff) I (P : Set X)) →
      ∀ h, ∃ w, Settles (exact read eff) I w (state (exact read eff) h (Γ : Set X)) := by
    intro H h
    have hf : (state (exact read eff) h (Γ : Set X)).Finite :=
      (Γ.finite_toSet.image (after eff (h.map Prod.fst))).subset fun z hz => by
        obtain ⟨x, hx, -, h⟩ := mem_state.1 hz; exact ⟨x, hx, h⟩
    have := exists_settles (read := read) (eff := eff) hL h0 hloc hf.toFinset fun Q hQ hk => ?_
    · simpa using this
    choose! g hg hr he using fun z (hz : z ∈ Q) => mem_state.1 (hf.mem_toFinset.1 (hQ hz))
    have := H (Q.image g) (Finset.image_subset_iff.2 hg) (Finset.card_image_le.trans hk)
    refine safe_down hI ?_ (fun l => by simpa [state_append] using this (h ++ l) :
      Safe (exact read eff) I (state (exact read eff) h (Q.image g : Finset X)))
    exact fun z hz => mem_state.2 ⟨g z, by simpa using ⟨z, hz, rfl⟩, hr z hz, he z hz⟩
  have h2 : (∀ h, ∃ w, Settles (exact read eff) I w (state (exact read eff) h (Γ : Set X))) →
      Safe (exact read eff) I (Γ : Set X) := fun H h => (H h).elim fun w hw => hw.winIn.cov
  have h3 : Safe (exact read eff) I (Γ : Set X) → ∀ P ⊆ Γ, P.card ≤ k → Safe (exact read eff) I (P : Set X) :=
    fun H P hP _ => safe_down hI (Finset.coe_subset.2 hP) H
  exact ⟨⟨h3, fun h => h2 (h1 h)⟩, ⟨fun h => h1 (h3 h), h2⟩⟩

/-- **The list is short.**  If small parts are settled within `N` acts whatever has been done, some list of about
`N |E|^N k log |Γ|` acts settles `Γ`. -/
theorem exists_settles_log [Fintype E] [Nonempty E] (hL : Lasts (exact read eff) I) (h0 : ∅ ∈ I) {k N : ℕ}
    (hloc : Local k I) (Γ : Finset X)
    (H : ∀ P ⊆ Γ, P.card ≤ k → ∀ h, WinIn (exact read eff) Set.univ I N (state (exact read eff) h (P : Set X))) :
    ∃ w : List E, w.length ≤ N * (⌊(Fintype.card E : ℝ) ^ N * (k * Real.log (Γ.card + 1))⌋₊ + 1) ∧
      Settles (exact read eff) I w (Γ : Set X) := by
  classical
  set q : ℝ := (Fintype.card E : ℝ) ^ N with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hq0 : 0 < q := by linarith
  let U : List E → Finset (Finset X) := fun w => (parts k Γ).filter fun P => ¬ Dealt read eff I w P
  have key : ∀ j : ℕ, ∃ w : List E, w.length = N * j ∧ ((U w).card : ℝ) ≤ (parts k Γ).card * (1 - 1 / q) ^ j := by
    intro j
    induction j with
    | zero => exact ⟨[], by simp, by simpa using Finset.card_filter_le _ _⟩
    | succ j ih =>
      obtain ⟨w, hw, hc⟩ := ih
      have hex : ∀ P ∈ U w, ∃ u : Fin N → E, Dealt read eff I (w ++ List.ofFn u) P := by
        intro P hP
        have hP := (Finset.mem_filter.1 (Finset.mem_filter.1 hP).1)
        obtain ⟨v, hv, hd⟩ := dealt_later (read := read) (eff := eff) h0 (H P (Finset.mem_powerset.1 hP.1) hP.2) w
        let v' := v ++ List.replicate (N - v.length) (Classical.arbitrary E)
        have hv' : v'.length = N := by simp [v']; omega
        refine ⟨fun i => v'.get (i.cast hv'.symm), ?_⟩
        have : List.ofFn (fun i : Fin N => v'.get (i.cast hv'.symm)) = v' := by
          apply List.ext_get <;> simp [hv']
        rw [this, ← List.append_assoc]
        exact hd.append hL h0 _
      choose! u hu using hex
      obtain ⟨a, -, ha⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := U w)
        (t := (Finset.univ : Finset (Fin N → E))) (f := u) (b := ((U w).card : ℝ) / q) (fun _ _ => Finset.mem_univ _)
        Finset.univ_nonempty (by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← hq,
            mul_div_cancel₀ _ hq0.ne'])
      refine ⟨w ++ List.ofFn a, by simp [hw, Nat.mul_succ], ?_⟩
      have hsub : U (w ++ List.ofFn a) ⊆ (U w).filter fun P => ¬ u P = a := by
        intro P hP
        obtain ⟨hP, hn⟩ := Finset.mem_filter.1 hP
        have hUw : P ∈ U w := Finset.mem_filter.2 ⟨hP, fun h => hn (h.append hL h0 _)⟩
        exact Finset.mem_filter.2 ⟨hUw, fun h => hn (h ▸ hu P hUw)⟩
      have h1 : ((U (w ++ List.ofFn a)).card : ℝ) ≤ ((U w).filter fun P => ¬ u P = a).card := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : (((U w).filter fun P => u P = a).card : ℝ) + ((U w).filter fun P => ¬ u P = a).card = (U w).card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := U w) (fun P => u P = a)
      have h3 : (0 : ℝ) ≤ 1 - 1 / q := by rw [sub_nonneg, div_le_one hq0]; exact hq1
      calc ((U (w ++ List.ofFn a)).card : ℝ) ≤ (U w).card * (1 - 1 / q) := by
            have : ((U w).card : ℝ) * (1 - 1 / q) = (U w).card - (U w).card / q := by ring
            linarith
        _ ≤ (parts k Γ).card * (1 - 1 / q) ^ j * (1 - 1 / q) := mul_le_mul_of_nonneg_right hc h3
        _ = _ := by ring
  set m := ⌊q * (k * Real.log (Γ.card + 1))⌋₊ + 1 with hm
  obtain ⟨w, hw, hc⟩ := key m
  refine ⟨w, hw.le, settles_of_dealt hloc fun P hP hk => ?_⟩
  by_contra hn
  have hmem : P ∈ parts k Γ := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.coe_subset.1 hP), hk⟩
  have hone : (1 : ℝ) ≤ (U w).card := by exact_mod_cast Finset.card_pos.2 ⟨P, Finset.mem_filter.2 ⟨hmem, hn⟩⟩
  have hM : ((parts k Γ).card : ℝ) ≤ Real.exp (k * Real.log (Γ.card + 1)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
    exact_mod_cast card_parts_le k Γ
  have h3 : (0 : ℝ) ≤ 1 - 1 / q := by rw [sub_nonneg, div_le_one hq0]; exact hq1
  have hexp : (1 - 1 / q) ^ m ≤ Real.exp (-(m / q)) := by
    have := pow_le_pow_left₀ h3 (Real.one_sub_le_exp_neg (1 / q)) m
    rw [← Real.exp_nat_mul] at this
    convert this using 2; ring
  have hlt : (k * Real.log (Γ.card + 1) : ℝ) < m / q := by
    rw [lt_div_iff₀ hq0, mul_comm]
    have := Nat.lt_floor_add_one (q * (k * Real.log (Γ.card + 1)))
    rw [hm]; push_cast; exact this
  have : ((U w).card : ℝ) < 1 := calc
    ((U w).card : ℝ) ≤ Real.exp (k * Real.log (Γ.card + 1)) * Real.exp (-(m / q)) :=
      hc.trans (mul_le_mul hM hexp (pow_nonneg h3 _) (Real.exp_pos _).le)
    _ < 1 := by rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
  linarith

end exact
/-! ## Knowing `f` for good is such a goal, with `k = 2` -/

section lasting
variable {read : E → X → O} {eff : E → X → X}

/-- The situations possible are alike in `f` now and after any further acts. -/
def Settled (eff : E → X → X) (f : X → Z) : Set (Set X) := {Γ | ∀ x ∈ Γ, ∀ y ∈ Γ, Alike eff f x y}

theorem settled_eq_lasting [Nonempty Z] (f : X → Z) : Settled eff f = Lasting (blindly eff) (told f) := by
  rw [lasting_blindly]
  ext Γ
  rw [mem_told]
  exact ⟨fun h x hx y hy => funext (h x hx y hy), fun h x hx y hy u => congrFun (h x hx y hy) u⟩

theorem settled_goal (f : X → Z) : Down (Settled eff f) ∧ Lasts (exact read eff) (Settled eff f) ∧
    ∅ ∈ Settled eff f ∧ Local 2 (Settled eff f) := by
  classical
  refine ⟨fun Γ Δ hs h x hx y hy => h x (hs hx) y (hs hy), ?_, fun _ h => h.elim, fun Γ h x hx y hy => ?_⟩
  · rintro Γ h e o _ ⟨x, hx, -, rfl⟩ _ ⟨y, hy, -, rfl⟩ u
    exact h x hx y hy (e :: u)
  · exact h {x, y} (by simp [Set.insert_subset_iff, hx, hy]) Finset.card_le_two x (by simp) y (by simp)

/-- If each pair of starts can be settled within `N` acts by a plan, whatever was done before, one list of about
`2 N |E|^N log |Γ|` acts settles `f` for good on `Γ`. -/
theorem exists_list_log [Fintype E] [Nonempty E] (f : X → Z) (Γ : Finset X) (N : ℕ)
    (H : ∀ P ⊆ Γ, P.card ≤ 2 → ∀ h, WinIn (exact read eff) Set.univ (Settled eff f) N
      (state (exact read eff) h (P : Set X))) :
    ∃ w : List E, w.length ≤ N * (⌊(Fintype.card E : ℝ) ^ N * (2 * Real.log (Γ.card + 1))⌋₊ + 1) ∧
      Settles (exact read eff) (Settled eff f) w (Γ : Set X) := by
  obtain ⟨-, hL, h0, hl⟩ := settled_goal (read := read) (eff := eff) f
  simpa using exists_settles_log hL h0 hl Γ H

end lasting

/-! ## Each hypothesis is needed, for every `k` -/

section sharp

/-- "Only situations with `p` are left." -/
def Only (p : X → Prop) : Set (Set X) := {Γ | ∀ x ∈ Γ, p x}

theorem only_down (p : X → Prop) : Down (Only p) := fun _ _ hs h x hx => h x (hs hx)
theorem only_empty (p : X → Prop) : ∅ ∈ Only p := fun _ h => h.elim
theorem only_local (p : X → Prop) : Local 1 (Only p) := fun Γ h x hx =>
  h {x} (by simpa using hx) (by simp) x (by simp)

/-- *Never blocked* is needed: act `j` is blocked at `j` and reaches the goal elsewhere. -/
theorem need_open (k : ℕ) : ∃ (T : Act (Option (Fin (k + 1))) (Fin (k + 1)) Unit) (I : Set (Set (Option (Fin (k + 1))))),
    Down I ∧ Lasts T I ∧ Local 1 I ∧ (∀ P : Finset (Option (Fin (k + 1))), P.card ≤ k → Safe T I (P : Set (Option (Fin (k + 1))))) ∧
      ¬ Win T I (Set.univ) := by
  classical
  let T : Act (Option (Fin (k + 1))) (Fin (k + 1)) Unit := fun j x _ x' => x ≠ some j ∧ x' = none
  have hpost : ∀ e o Γ, post T e o Γ ∈ Only (· = none) := by rintro e o Γ x ⟨y, -, -, h⟩; exact h
  refine ⟨T, Only (· = none), only_down _, fun Γ _ e o => hpost e o Γ, only_local _, fun P hP h => ?_, fun h => ?_⟩
  · have hL : Lasts T (Only (· = none)) := fun Γ _ e o => hpost e o Γ
    cases h with
    | cons p h => exact .goal (hL.state h (hpost _ _ _))
    | nil =>
      obtain ⟨j, hj⟩ : ∃ j, some j ∉ P := by
        by_contra hn
        push Not at hn
        have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := P) (some : Fin (k + 1) → _) (fun j _ => hn j)
          (Option.some_injective _).injOn
        simp at this; omega
      refine .step _ ⟨j, trivial, fun x hx => ⟨(), none, ?_, rfl⟩, rfl⟩ ?_
      · rintro rfl; exact hj hx
      · rintro _ ⟨o, rfl⟩; exact .goal (hpost _ _ _)
  · refine not_cov_iff.2 ⟨{Set.univ}, rfl, ?_⟩ h
    rintro _ rfl
    refine ⟨fun h => by simpa using h (some 0) trivial, ?_⟩
    rintro _ ⟨e, -, ho, rfl⟩
    obtain ⟨_, _, h, _⟩ := ho (some e) trivial
    exact (h rfl).elim

/-- *Lasting* is needed: blind permutations of `k + 1` points, and the goal "not at `0` now". -/
theorem need_lasts (k : ℕ) : ∃ (eff : Equiv.Perm (Fin (k + 1)) → Fin (k + 1) → Fin (k + 1)) (I : Set (Set (Fin (k + 1)))),
    Down I ∧ Local 1 I ∧ (∀ P : Finset (Fin (k + 1)), P.card ≤ k → Safe (exact (fun _ _ => ()) eff) I (P : Set (Fin (k + 1)))) ∧
      ¬ Win (exact (fun _ _ => ()) eff) I Set.univ := by
  classical
  refine ⟨fun σ x => σ x, Only (· ≠ 0), only_down _, only_local _, fun P hP h => ?_, fun h => ?_⟩
  · have hP : (P : Set (Fin (k + 1))) ≠ Set.univ := fun h => by
      rw [Finset.coe_eq_univ] at h; subst h; simp at hP
    generalize (P : Set (Fin (k + 1))) = S at hP
    induction h generalizing S with
    | nil =>
      obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).1 hP
      refine .step _ ⟨Equiv.swap a 0, trivial, exact_open _ _ _ _, rfl⟩ ?_
      rintro _ ⟨o, rfl⟩
      refine .goal ?_
      rintro _ ⟨x, hx, -, rfl⟩ h0
      refine ha ?_
      have : x = a := (Equiv.swap a 0).injective (by simpa using h0)
      exact this ▸ hx
    | cons p h ih =>
      refine ih _ fun hu => hP (Set.eq_univ_of_forall fun x => ?_)
      obtain ⟨y, hy, -, h⟩ := hu.ge (Set.mem_univ (p.1 x))
      exact p.1.injective h ▸ hy
  · refine not_cov_iff.2 ⟨{Set.univ}, rfl, ?_⟩ h
    rintro _ rfl
    refine ⟨fun h => h 0 trivial rfl, ?_⟩
    rintro _ ⟨σ, -, -, rfl⟩
    exact ⟨_, ⟨(), rfl⟩, Set.eq_univ_of_forall fun x => ⟨σ.symm x, trivial, rfl, by simp⟩⟩

/-- *Never lost* cannot be weakened to "can be settled now": act `j` ruins situation `j` and wins at the others. -/
theorem need_safe (k : ℕ) : ∃ (eff : Fin (k + 1) → Fin (k + 1) ⊕ Bool → Fin (k + 1) ⊕ Bool)
    (I : Set (Set (Fin (k + 1) ⊕ Bool))), Down I ∧ Lasts (exact (fun _ _ => ()) eff) I ∧ Local 1 I ∧
      (∀ P : Finset (Fin (k + 1)), P.card ≤ k → Win (exact (fun _ _ => ()) eff) I (Sum.inl '' (P : Set _))) ∧
      ¬ Win (exact (fun _ _ => ()) eff) I (Set.range Sum.inl) := by
  classical
  let eff : Fin (k + 1) → Fin (k + 1) ⊕ Bool → Fin (k + 1) ⊕ Bool := fun j x =>
    x.elim (fun i => .inr (decide (i ≠ j))) .inr
  refine ⟨eff, Only (· = .inr true), only_down _, ?_, only_local _, fun P hP => ?_, fun h => ?_⟩
  · rintro Γ h e o _ ⟨x, hx, -, rfl⟩; rw [h x hx]; rfl
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra hn
      push Not at hn
      rw [← Finset.eq_univ_iff_forall] at hn
      subst hn; simp at hP
    refine .step _ ⟨j, trivial, exact_open _ _ _ _, rfl⟩ ?_
    rintro _ ⟨o, rfl⟩
    refine .goal ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, -, rfl⟩
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [eff, this]
  · refine not_cov_iff.2 ⟨{Δ | Set.range Sum.inl ⊆ Δ ∨ .inr false ∈ Δ}, .inl subset_rfl, fun Δ hΔ => ⟨fun h => ?_, ?_⟩⟩ h
    · rcases hΔ with hΔ | hΔ
      · have := h _ (hΔ ⟨0, rfl⟩); simp at this
      · have := h _ hΔ; simp at this
    · rintro _ ⟨j, -, -, rfl⟩
      refine ⟨_, ⟨(), rfl⟩, .inr ?_⟩
      rcases hΔ with hΔ | hΔ
      · exact ⟨_, hΔ ⟨j, rfl⟩, rfl, by simp [eff]⟩
      · exact ⟨_, hΔ, rfl, rfl⟩

/-- A list of bits still to be played wrongly: one deviation reaches the goal `none`. -/
def dodge (c : Bool) : Option (List Bool) → Option (List Bool)
  | some (b :: l) => if c = b then some l else none
  | _ => none

/-- *Finite* is needed, and `log |Γ|` is the right order.  Two blind acts; from anywhere any one situation wins in one act;
yet all situations together never win, and some `2^L` of them need more than `L` acts, for every `L`. -/
theorem need_finite_and_log : Lasts (exact (fun _ _ => ()) dodge) (Only (· = none)) ∧
    (∀ P : Finset (Option (List Bool)), P.card ≤ 1 → ∀ h,
      WinIn (exact (fun _ _ => ()) dodge) Set.univ (Only (· = none)) 1 (state (exact (fun _ _ => ()) dodge) h (P : Set _))) ∧
    ¬ Win (exact (fun _ _ => ()) dodge) (Only (· = none)) Set.univ ∧
    ∀ L : ℕ, ∃ Γ : Finset (Option (List Bool)), Γ.card = 2 ^ L ∧
      ∀ n, WinIn (exact (fun _ _ => ()) dodge) Set.univ (Only (· = none)) n (Γ : Set _) → L < n := by
  classical
  refine ⟨?_, fun P hP h => ?_, fun h => ?_, fun L => ?_⟩
  · rintro Γ h e o _ ⟨x, hx, -, rfl⟩; rw [h x hx]; rfl
  · have hs : ∀ x ∈ state (exact (fun _ _ => ()) dodge) h (P : Set _),
        ∀ y ∈ state (exact (fun _ _ => ()) dodge) h (P : Set _), x = y := by
      intro x hx y hy
      obtain ⟨a, ha, -, rfl⟩ := mem_state.1 hx
      obtain ⟨b, hb, -, rfl⟩ := mem_state.1 hy
      rw [Finset.card_le_one.1 hP a ha b hb]
    generalize state (exact (fun _ _ => ()) dodge) h (P : Set _) = S at hs
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · exact .inl (only_empty _)
    obtain ⟨c, hc⟩ : ∃ c, dodge c x = none := by
      rcases x with _ | _ | ⟨b, l⟩
      exacts [⟨true, rfl⟩, ⟨true, rfl⟩, ⟨!b, by simp [dodge]⟩]
    refine winIn_succ.2 (.inr ⟨c, trivial, exact_open _ _ _ _, fun o => ?_⟩)
    rintro _ ⟨y, hy, -, rfl⟩
    rw [hs y hy x hx, hc]
  · refine not_cov_iff.2 ⟨{Δ | Set.range some ⊆ Δ}, fun _ _ => trivial, fun Δ hΔ => ⟨fun h => ?_, ?_⟩⟩ h
    · have := h _ (hΔ ⟨[], rfl⟩); simp at this
    · rintro _ ⟨c, -, -, rfl⟩
      refine ⟨_, ⟨(), rfl⟩, ?_⟩
      rintro _ ⟨l, rfl⟩
      exact ⟨_, hΔ ⟨c :: l, rfl⟩, rfl, by simp [dodge]⟩
  · refine ⟨Finset.univ.image fun u : Fin L → Bool => some (List.ofFn u), ?_, fun n h => ?_⟩
    · rw [Finset.card_image_of_injective _ fun u v h => List.ofFn_injective (Option.some.inj h)]; simp
    · have key : ∀ (n L : ℕ) (Δ : Set (Option (List Bool))), (∀ l : List Bool, l.length = L → some l ∈ Δ) →
          WinIn (exact (fun _ _ => ()) dodge) Set.univ (Only (· = none)) n Δ → L < n := by
        have base : ∀ (L : ℕ) (Δ : Set (Option (List Bool))), (∀ l : List Bool, l.length = L → some l ∈ Δ) →
            Δ ∉ Only (· = none) := fun L Δ hΔ h => by
          have := h _ (hΔ (List.replicate L true) (by simp)); simp at this
        intro n
        induction n with
        | zero => exact fun L Δ hΔ h => (base L Δ hΔ h).elim
        | succ n ih =>
          intro L Δ hΔ h
          rcases winIn_succ.1 h with h | ⟨c, -, -, h⟩
          · exact (base L Δ hΔ h).elim
          · cases L with
            | zero => omega
            | succ L =>
              have := ih L (post (exact (fun _ _ => ()) dodge) c () Δ)
                (fun l hl => ⟨_, hΔ (c :: l) (by simp [hl]), rfl, by simp [dodge]⟩) (h ())
              omega
      refine key n L _ (fun l hl => ?_) h
      subst hl
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨l.get, by simp⟩

/-- Place a coin (it lands on a side, which is read), then name the side: right wins, wrong puts the coin back. -/
def coin : Act (Option (Option Bool)) (Option Bool) (Option Bool) := fun e x o x' =>
  match e, x with
  | _, none => o = none ∧ x' = none
  | none, some none => ∃ b, o = some b ∧ x' = some (some b)
  | none, some (some b) => o = some b ∧ x' = some (some b)
  | some _, some none => o = none ∧ x' = some none
  | some c, some (some b) => o = none ∧ x' = if c = b then none else some none

/-- *Exact* is needed for a fixed list, though not for `safe_local`: with several effects a start can be never lost, and
settled within two acts by choosing, while no fixed list settles it. -/
theorem need_exact : (∀ e, Open coin e Set.univ) ∧ Lasts coin (Only (· = none)) ∧
    Safe coin (Only (· = none)) Set.univ ∧ WinIn coin Set.univ (Only (· = none)) 2 {some none} ∧
    ∀ w, ¬ Settles coin (Only (· = none)) w {some none} := by
  have two : ∀ (o : Option Bool) (Γ : Set (Option (Option Bool))),
      WinIn coin Set.univ (Only (· = none)) 1 (post coin none o Γ) := by
    intro o Γ
    refine winIn_succ.2 (.inr ⟨some (o.getD true), trivial, ?_, ?_⟩)
    · rintro (_ | _ | b) - <;> exact ⟨_, _, rfl, rfl⟩
    · rintro o' x ⟨y, ⟨z, -, hz⟩, hy⟩
      rcases z with _ | _ | b
      · obtain ⟨rfl, rfl⟩ := hz; exact hy.2
      · obtain ⟨b, rfl, rfl⟩ := hz; simpa using hy.2
      · obtain ⟨rfl, rfl⟩ := hz; simpa using hy.2
  have hopen : ∀ e, Open coin e Set.univ := by
    rintro (_ | c) (_ | _ | b) - 
    exacts [⟨_, _, rfl, rfl⟩, ⟨_, _, true, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩]
  have all : ∀ Γ, WinIn coin Set.univ (Only (· = none)) 2 Γ := fun Γ =>
    winIn_succ.2 (.inr ⟨none, trivial, fun x _ => hopen none x trivial, fun o => two o Γ⟩)
  refine ⟨hopen, ?_, fun h => (all _).cov, all _, ?_⟩
  · rintro Γ h (_ | e) o x ⟨y, hy, hx⟩ <;> (obtain rfl := h y hy; exact hx.2)
  · have key : ∀ w : List (Option Bool),
        (∃ h : List (Option Bool × Option Bool), h.map Prod.fst = w ∧ ∃ z, z ≠ none ∧ z ∈ state coin h {some none}) ∧
        ∃ b, ∃ h : List (Option Bool × Option Bool), h.map Prod.fst = w ∧ ∃ z, z ≠ none ∧ z ∈ state coin h {some (some b)} := by
      intro w
      have go : ∀ (e o : Option Bool) (x y z : Option (Option Bool)) (h : List (Option Bool × Option Bool)),
          coin e x o y → z ∈ state coin h {y} → z ∈ state coin ((e, o) :: h) {x} := fun e o x y z h hc hz =>
        state_mono h (Set.singleton_subset_iff.2 (show y ∈ post coin e o {x} from ⟨x, rfl, hc⟩)) hz
      induction w with
      | nil => exact ⟨⟨[], rfl, _, by simp, rfl⟩, true, [], rfl, _, by simp, rfl⟩
      | cons e w ih =>
        obtain ⟨⟨h, hw, z, hz, hm⟩, b, h', hw', z', hz', hm'⟩ := ih
        rcases e with _ | c
        · exact ⟨⟨(none, some b) :: h', by simp [hw'], z', hz', go _ _ _ _ _ _ ⟨b, rfl, rfl⟩ hm'⟩,
            b, (none, some b) :: h', by simp [hw'], z', hz', go _ _ _ _ _ _ ⟨rfl, rfl⟩ hm'⟩
        · exact ⟨⟨(some c, none) :: h, by simp [hw], z, hz, go _ _ _ _ _ _ ⟨rfl, rfl⟩ hm⟩,
            !c, (some c, none) :: h, by simp [hw], z, hz, go _ _ _ _ _ _ ⟨rfl, by simp⟩ hm⟩
    intro w hw
    obtain ⟨⟨h, hh, z, hz, hm⟩, -⟩ := key w
    exact hz (hw h hh z hm)

/-! ## The number of acts must enter the bound -/

/-- Few members of `β` serve all of `α`, if each member of `α` is served by a fraction `1 / Q` of `β`. -/
theorem exists_cover {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (r : α → β → Prop) [∀ a b, Decidable (r a b)]
    {Q : ℝ} (hQ : 1 ≤ Q) (h : ∀ a, (Fintype.card β : ℝ) ≤ Q * (Finset.univ.filter (r a)).card) :
    ∃ B : Finset β, B.card ≤ ⌊Q * Real.log (Fintype.card α)⌋₊ + 1 ∧ ∀ a, ∃ b ∈ B, r a b := by
  classical
  have hQ0 : 0 < Q := by linarith
  have h3 : (0 : ℝ) ≤ 1 - 1 / Q := by rw [sub_nonneg, div_le_one hQ0]; exact hQ
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  let U : Finset β → Finset α := fun B => Finset.univ.filter fun a => ∀ b ∈ B, ¬ r a b
  have key : ∀ j : ℕ, ∃ B : Finset β, B.card ≤ j ∧ ((U B).card : ℝ) ≤ Fintype.card α * (1 - 1 / Q) ^ j := by
    intro j
    induction j with
    | zero => exact ⟨∅, by simp, by simp [U]⟩
    | succ j ih =>
      obtain ⟨B, hB, hc⟩ := ih
      obtain ⟨b, -, hb⟩ : ∃ b ∈ (Finset.univ : Finset β),
          ((U B).card : ℝ) / Q ≤ ((U B).filter fun a => r a b).card := by
        refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
        have : ∑ b : β, (((U B).filter fun a => r a b).card : ℝ) = ∑ a ∈ U B, ((Finset.univ.filter (r a)).card : ℝ) := by
          exact_mod_cast (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U B) (t := Finset.univ) r).symm
        rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (Fintype.card β : ℝ) * ((U B).card / Q) = ∑ a ∈ U B, (Fintype.card β : ℝ) / Q := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun a _ => by rw [div_le_iff₀ hQ0, mul_comm]; exact h a
      refine ⟨insert b B, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      have hsub : U (insert b B) ⊆ (U B).filter fun a => ¬ r a b := by
        intro a ha
        have := (Finset.mem_filter.1 ha).2
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b' hb' =>
          this b' (Finset.mem_insert_of_mem hb')⟩, this b (Finset.mem_insert_self _ _)⟩
      have h1 : ((U (insert b B)).card : ℝ) ≤ ((U B).filter fun a => ¬ r a b).card := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : (((U B).filter fun a => r a b).card : ℝ) + ((U B).filter fun a => ¬ r a b).card = (U B).card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := U B) (fun a => r a b)
      calc ((U (insert b B)).card : ℝ) ≤ (U B).card * (1 - 1 / Q) := by
            have : ((U B).card : ℝ) * (1 - 1 / Q) = (U B).card - (U B).card / Q := by ring
            linarith
        _ ≤ Fintype.card α * (1 - 1 / Q) ^ j * (1 - 1 / Q) := mul_le_mul_of_nonneg_right hc h3
        _ = _ := by ring
  obtain ⟨B, hB, hc⟩ := key (⌊Q * Real.log (Fintype.card α)⌋₊ + 1)
  refine ⟨B, hB, fun a => ?_⟩
  by_contra hn
  push Not at hn
  have hone : (1 : ℝ) ≤ (U B).card := by
    exact_mod_cast Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩⟩
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  set m := ⌊Q * Real.log (Fintype.card α)⌋₊ + 1 with hm
  have hexp : (1 - 1 / Q) ^ m ≤ Real.exp (-(m / Q)) := by
    have := pow_le_pow_left₀ h3 (Real.one_sub_le_exp_neg (1 / Q)) m
    rw [← Real.exp_nat_mul] at this
    convert this using 2; ring
  have hlt : Real.log (Fintype.card α) < m / Q := by
    rw [lt_div_iff₀ hQ0, mul_comm, hm]; push_cast; exact Nat.lt_floor_add_one _
  have : ((U B).card : ℝ) < 1 := calc
    ((U B).card : ℝ) ≤ Real.exp (Real.log (Fintype.card α)) * Real.exp (-(m / Q)) := by
      rw [Real.exp_log hα]; exact hc.trans (mul_le_mul_of_nonneg_left hexp hα.le)
    _ < 1 := by rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
  linarith

/-- A list of keys: the act that matches the first reaches the goal `none`, any other uses that key up. -/
def key {q : ℕ} (c : Fin q) : Option (List (Fin q)) → Option (List (Fin q))
  | some (b :: l) => if c = b then none else some l
  | _ => none

/-- With `q` blind acts and one act enough from anywhere, some `Γ` of about `(q / (q - 1)) ^ L * L * log q` situations needs
more than `L` acts: so `L` is about `q log |Γ|`, and the factor `|E|` in `exists_settles_log` at `N = 1` is not waste. -/
theorem need_card (q : ℕ) (hq : 2 ≤ q) : Lasts (exact (fun _ _ => ()) (key (q := q))) (Only (· = none)) ∧
    (∀ P : Finset (Option (List (Fin q))), P.card ≤ 1 → ∀ h, WinIn (exact (fun _ _ => ()) key) Set.univ
      (Only (· = none)) 1 (state (exact (fun _ _ => ()) key) h (P : Set (Option (List (Fin q)))))) ∧
    ∀ L : ℕ, ∃ Γ : Finset (Option (List (Fin q))),
      Γ.card ≤ ⌊((q : ℝ) / (q - 1)) ^ L * (L * Real.log q)⌋₊ + 1 ∧
      ∀ n, WinIn (exact (fun _ _ => ()) key) Set.univ (Only (· = none)) n (Γ : Set (Option (List (Fin q)))) → L < n := by
  classical
  have hq1 : (0 : ℝ) < q - 1 := by have : (2 : ℝ) ≤ q := by exact_mod_cast hq
                                   linarith
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, fun P hP h => ?_, fun L => ?_⟩
  · rintro Γ h e o _ ⟨x, hx, -, rfl⟩; rw [h x hx]; rfl
  · have hs : ∀ x ∈ state (exact (fun _ _ => ()) key) h (P : Set (Option (List (Fin q)))),
        ∀ y ∈ state (exact (fun _ _ => ()) key) h (P : Set (Option (List (Fin q)))), x = y := by
      intro x hx y hy
      obtain ⟨a, ha, -, rfl⟩ := mem_state.1 hx
      obtain ⟨b, hb, -, rfl⟩ := mem_state.1 hy
      rw [Finset.card_le_one.1 hP a ha b hb]
    generalize state (exact (fun _ _ => ()) key) h (P : Set (Option (List (Fin q)))) = S at hs
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · exact .inl (only_empty _)
    obtain ⟨c, hc⟩ : ∃ c, key c x = none := by
      rcases x with _ | _ | ⟨b, l⟩
      exacts [⟨Classical.arbitrary _, rfl⟩, ⟨Classical.arbitrary _, rfl⟩, ⟨b, by simp [key]⟩]
    refine winIn_succ.2 (.inr ⟨c, trivial, exact_open _ _ _ _, fun o => ?_⟩)
    rintro _ ⟨y, hy, -, rfl⟩
    rw [hs y hy x hx, hc]
  · obtain ⟨B, hB, hr⟩ := exists_cover (α := Fin L → Fin q) (β := Fin L → Fin q) (fun w l => ∀ i, w i ≠ l i)
      (Q := ((q : ℝ) / (q - 1)) ^ L) (one_le_pow₀ (by rw [one_le_div hq1]; linarith)) (fun w => by
        have : (Finset.univ.filter fun l : Fin L → Fin q => ∀ i, w i ≠ l i) =
            Fintype.piFinset fun i => Finset.univ.erase (w i) := by
          ext l; simp [Fintype.mem_piFinset, eq_comm]
        rw [this, Fintype.card_piFinset]
        simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Finset.prod_const,
          Fintype.card_fun]
        push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
        rw [← mul_pow, div_mul_cancel₀ _ hq1.ne'])
    refine ⟨B.image fun u => some (List.ofFn u), Finset.card_image_le.trans (hB.trans (by simp)), fun n h => ?_⟩
    have main : ∀ (n L : ℕ) (Δ : Set (Option (List (Fin q)))),
        (∀ w : List (Fin q), w.length = L → ∃ l, some l ∈ Δ ∧ List.Forall₂ (· ≠ ·) w l) →
        WinIn (exact (fun _ _ => ()) key) Set.univ (Only (· = none)) n Δ → L < n := by
      have base : ∀ (L : ℕ) (Δ : Set (Option (List (Fin q)))),
          (∀ w : List (Fin q), w.length = L → ∃ l, some l ∈ Δ ∧ List.Forall₂ (· ≠ ·) w l) → Δ ∉ Only (· = none) := by
        intro L Δ hΔ h
        obtain ⟨l, hl, -⟩ := hΔ (List.replicate L (Classical.arbitrary _)) (by simp)
        have := h _ hl; simp at this
      intro n
      induction n with
      | zero => exact fun L Δ hΔ h => (base L Δ hΔ h).elim
      | succ n ih =>
        intro L Δ hΔ h
        rcases winIn_succ.1 h with h | ⟨c, -, -, h⟩
        · exact (base L Δ hΔ h).elim
        · cases L with
          | zero => omega
          | succ L =>
            have := ih L (post (exact (fun _ _ => ()) key) c () Δ) (fun w hw => by
              obtain ⟨l, hl, hf⟩ := hΔ (c :: w) (by simp [hw])
              obtain ⟨b, l', hcb, hf', rfl⟩ := List.forall₂_cons_left_iff.1 hf
              exact ⟨l', ⟨_, hl, rfl, by simp [key, hcb]⟩, hf'⟩) (h ())
            omega
    refine main n L _ (fun w hw => ?_) h
    subst hw
    obtain ⟨l, hl, hd⟩ := hr w.get
    refine ⟨List.ofFn l, Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, hl, rfl⟩), ?_⟩
    rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i h1 h2 => by simpa using hd ⟨i, h1⟩⟩

/-- When acts abound no logarithm is possible: each of the `n.choose k` parts of size `k` may need an act of its own,
even for blind acts, a lasting goal seen on `k` situations, and one act enough for each small part at any time. -/
theorem need_parts (n k : ℕ) (hk : 1 ≤ k) : ∃ (eff : Finset (Fin n) → Fin n × Finset (Finset (Fin n)) → Fin n × Finset (Finset (Fin n)))
    (I : Set (Set (Fin n × Finset (Finset (Fin n))))) (Γ : Finset (Fin n × Finset (Finset (Fin n)))),
    Down I ∧ Lasts (exact (fun _ _ => ()) eff) I ∧ ∅ ∈ I ∧ Local k I ∧ Γ.card = n ∧
    (∀ P : Finset (Fin n × Finset (Finset (Fin n))), P.card ≤ k → ∀ h, WinIn (exact (fun _ _ => ()) eff) Set.univ I 1
      (state (exact (fun _ _ => ()) eff) h (P : Set (Fin n × Finset (Finset (Fin n)))))) ∧
    ∀ m, WinIn (exact (fun _ _ => ()) eff) Set.univ I m (Γ : Set (Fin n × Finset (Finset (Fin n)))) → n.choose k ≤ m := by
  classical
  let eff : Finset (Fin n) → Fin n × Finset (Finset (Fin n)) → Fin n × Finset (Finset (Fin n)) :=
    fun A x => (x.1, insert A x.2)
  let I : Set (Set (Fin n × Finset (Finset (Fin n)))) :=
    {Γ | ∀ A : Finset (Fin n), A.card = k → ¬ ∀ i ∈ A, ∃ S, (i, S) ∈ Γ ∧ A ∉ S}
  have hloc : Local k I := by
    intro Γ h A hA hb
    choose! S hS hn using hb
    refine h (A.image fun i => (i, S i)) ?_ (Finset.card_image_le.trans hA.le) A hA
      fun i hi => ⟨S i, by simpa using hi, hn i hi⟩
    intro x; simp only [Finset.coe_image]; rintro ⟨i, hi, rfl⟩; exact hS i hi
  refine ⟨eff, I, Finset.univ.image fun i => (i, ∅), ?_, ?_, ?_, hloc, ?_, fun P hP h => ?_, fun m h => ?_⟩
  · exact fun Γ Δ hs h A hA hb => h A hA fun i hi => (hb i hi).imp fun S hS => ⟨hs hS.1, hS.2⟩
  · intro Γ h e o A hA hb
    refine h A hA fun i hi => ?_
    obtain ⟨S, ⟨⟨j, S'⟩, hx, -, he⟩, hn⟩ := hb i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨S', hx, fun h => hn (Finset.mem_insert_of_mem h)⟩
  · intro A hA hb
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (hA ▸ hk : 0 < A.card)
    obtain ⟨S, h, -⟩ := hb i hi
    exact h
  · rw [Finset.card_image_of_injective _ fun i j h => congrArg Prod.fst h]; simp
  · obtain ⟨Q, hQ, hQk⟩ : ∃ Q : Finset (Fin n × Finset (Finset (Fin n))),
        (Q : Set _) = state (exact (fun _ _ => ()) eff) h (P : Set _) ∧ Q.card ≤ k := by
      have hf := (P.finite_toSet.image (after eff (h.map Prod.fst))).subset
        (t := state (exact (fun _ _ => ()) eff) h (P : Set (Fin n × Finset (Finset (Fin n)))))
        (fun z hz => by obtain ⟨x, hx, -, h⟩ := mem_state.1 hz; exact ⟨x, hx, h⟩)
      refine ⟨hf.toFinset, by simp, le_trans (Finset.card_le_card (t := P.image (after eff (h.map Prod.fst))) ?_)
        (Finset.card_image_le.trans hP)⟩
      intro z hz
      obtain ⟨x, hx, -, h⟩ := mem_state.1 (hf.mem_toFinset.1 hz)
      exact Finset.mem_image.2 ⟨x, hx, h⟩
    rw [← hQ]
    by_cases hg : (Q : Set (Fin n × Finset (Finset (Fin n)))) ∈ I
    · exact .inl hg
    obtain ⟨A, hA, hb⟩ : ∃ A : Finset (Fin n), A.card = k ∧ ∀ i ∈ A, ∃ S, (i, S) ∈ Q ∧ A ∉ S := by
      by_contra hn; exact hg fun A hA hb => hn ⟨A, hA, hb⟩
    have himg : A = Q.image Prod.fst := Finset.eq_of_subset_of_card_le
      (fun i hi => by obtain ⟨S, hS, -⟩ := hb i hi; exact Finset.mem_image.2 ⟨_, hS, rfl⟩)
      (Finset.card_image_le.trans (hQk.trans hA.ge))
    refine winIn_succ.2 (.inr ⟨A, trivial, exact_open _ _ _ _, fun o B hB hb' => ?_⟩)
    have hBA : B ⊆ A := fun i hi => by
      obtain ⟨S, ⟨x, hx, -, he⟩, -⟩ := hb' i hi
      rw [himg]; exact Finset.mem_image.2 ⟨x, hx, congrArg Prod.fst he⟩
    obtain rfl := Finset.eq_of_subset_of_card_le hBA (hA.trans hB.symm).le
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (hB ▸ hk : 0 < B.card)
    obtain ⟨S, ⟨x, hx, -, he⟩, hn⟩ := hb' i hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact hn (Finset.mem_insert_self _ _)
  · have main : ∀ (m : ℕ) (S : Finset (Finset (Fin n))) (Δ : Set (Fin n × Finset (Finset (Fin n)))),
        (∀ i, (i, S) ∈ Δ) → WinIn (exact (fun _ _ => ()) eff) Set.univ I m Δ → n.choose k ≤ S.card + m := by
      have base : ∀ (S : Finset (Finset (Fin n))) (Δ : Set (Fin n × Finset (Finset (Fin n)))),
          (∀ i, (i, S) ∈ Δ) → Δ ∈ I → n.choose k ≤ S.card := by
        intro S Δ hΔ hg
        have := Finset.card_le_card (s := Finset.powersetCard k (Finset.univ : Finset (Fin n))) (t := S) fun A hA => by
          by_contra hn
          exact hg A (Finset.mem_powersetCard.1 hA).2 fun i _ => ⟨S, hΔ i, hn⟩
        simpa using this
      intro m
      induction m with
      | zero => exact fun S Δ hΔ h => base S Δ hΔ h
      | succ m ih =>
        intro S Δ hΔ h
        rcases winIn_succ.1 h with h | ⟨A, -, -, h⟩
        · have := base S Δ hΔ h; omega
        · have := ih (insert A S) (post (exact (fun _ _ => ()) eff) A () Δ) (fun i => ⟨_, hΔ i, rfl, rfl⟩) (h ())
          have := Finset.card_insert_le A S
          omega
    simpa using main m ∅ _ (fun i => by simp) h

end sharp

/-- Open: the true growth in `N`, here for two acts and `k = 1`.  `exists_settles_log` gives `N * 2 ^ N`. -/
def NextProblem : Prop := ∃ C θ : ℝ, 0 < C ∧ 1 ≤ θ ∧ θ < 2 ∧ ∀ (X O : Type) (read : Bool → X → O) (eff : Bool → X → X)
  (I : Set (Set X)) (N : ℕ) (Γ : Finset X), Down I → Lasts (exact read eff) I → ∅ ∈ I → Local 1 I →
  (∀ x ∈ Γ, ∀ h, WinIn (exact read eff) Set.univ I N (state (exact read eff) h {x})) →
  ∃ w : List Bool, (w.length : ℝ) ≤ C * θ ^ N * Real.log (Γ.card + 1) + C * N ∧ Settles (exact read eff) I w (Γ : Set X)

end Acts

#print axioms Acts.safe_local
#print axioms Acts.safe_iff
#print axioms Acts.exists_settles
#print axioms Acts.exists_settles_log
#print axioms Acts.settled_eq_lasting
#print axioms Acts.exists_list_log
#print axioms Acts.need_open
#print axioms Acts.need_lasts
#print axioms Acts.need_safe
#print axioms Acts.need_finite_and_log
#print axioms Acts.need_exact
#print axioms Acts.need_card
#print axioms Acts.exists_settles_card
#print axioms Acts.need_parts
