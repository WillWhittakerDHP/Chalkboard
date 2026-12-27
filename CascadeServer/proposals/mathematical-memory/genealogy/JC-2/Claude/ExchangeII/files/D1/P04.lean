import CascadeMemory.Dynamics.Courses.ConditionTraces
import CascadeMemory.Withdrawal.Partners.Equivalence
set_option autoImplicit false
namespace P04
open Cascade.Dynamics.Courses Cascade.Dynamics.Runs Cascade.Withdrawal.Partners
open Cascade.Dynamics.Bisimulation (LTS)
variable {X L : Type} {S S' : LTS X L} {C : X → Prop}

/-- The traces of `C` along `w`, as a relation from starting states to traces. -/
def traces (S : LTS X L) (C : X → Prop) (w : List L) : X → List Prop → Prop := fun x v => CondTrace S C x w v

theorem exec_iff {x : X} {w : List L} : (∃ z, Run S x w z) ↔ ∃ v, CondTrace S C x w v :=
  ⟨fun ⟨_, h⟩ => (exists_condTrace (.nil x) h).imp fun _ h => h.1, fun ⟨_, h⟩ => h.exists_run.imp fun _ h => h.1⟩

/-- Being possible, permitting and forcing are together one two-set hitting profile of the trace relation. -/
theorem verdicts_iff_profileEq (w : List L) :
    (∀ x, ((∃ z, Run S x w z) ↔ ∃ z, Run S' x w z) ∧ (Permits S C x w ↔ Permits S' C x w) ∧
      (Forces S C x w ↔ Forces S' C x w)) ↔
    ProfileEq {{v | Passes v}, {v | ¬ Passes v}} (traces S C w) (traces S' C w) := by
  have hp (T : LTS X L) (x : X) : Permits T C x w ↔ Hits (traces T C w) x {v | Passes v} := permits_iff
  have hn (T : LTS X L) (x : X) : Hits (traces T C w) x {v | ¬ Passes v} ↔ (∃ z, Run T x w z) ∧ ¬ Forces T C x w := by
    rw [forces_iff, exec_iff (C := C)]
    constructor
    · rintro ⟨v, hv, hP⟩; exact ⟨⟨v, hv⟩, fun h => hP (h.2 v hv)⟩
    · rintro ⟨he, h⟩
      by_contra hc
      exact h ⟨he, fun v hv => by_contra fun hP => hc ⟨v, hv, hP⟩⟩
  have hf (T : LTS X L) (x : X) (h : Forces T C x w) : ∃ z, Run T x w z := h.1
  have he (T : LTS X L) (x : X) : (∃ z, Run T x w z) ↔
      Hits (traces T C w) x {v | Passes v} ∨ Hits (traces T C w) x {v | ¬ Passes v} := by
    rw [exec_iff (C := C)]
    constructor
    · rintro ⟨v, hv⟩; by_cases h : Passes v; exacts [.inl ⟨v, hv, h⟩, .inr ⟨v, hv, h⟩]
    · rintro (⟨v, hv, -⟩ | ⟨v, hv, -⟩) <;> exact ⟨v, hv⟩
  constructor
  · rintro h x A (rfl | rfl)
    · exact (hp S x).symm.trans ((h x).2.1.trans (hp S' x))
    · exact (hn S x).trans ((and_congr (h x).1 (not_congr (h x).2.2)).trans (hn S' x).symm)
  · intro h x
    have h1 : Hits (traces S C w) x {v | Passes v} ↔ Hits (traces S' C w) x {v | Passes v} := h x _ (.inl rfl)
    have h2 : Hits (traces S C w) x {v | ¬ Passes v} ↔ Hits (traces S' C w) x {v | ¬ Passes v} := h x _ (.inr rfl)
    have h3 := (he S x).trans ((or_congr h1 h2).trans (he S' x).symm)
    refine ⟨h3, (hp S x).trans (h1.trans (hp S' x).symm), ?_⟩
    have h4 := (hn S x).symm.trans (h2.trans (hn S' x))
    exact ⟨fun h => by_contra fun hc => (h4.2 ⟨h3.1 (hf S x h), hc⟩).2 h,
      fun h => by_contra fun hc => (h4.1 ⟨h3.2 (hf S' x h), hc⟩).2 h⟩

/-! ## A recorder that carries a pattern, and a stop -/

/-- States carry the rest of a pattern; every letter uses up one entry, and the new letter `none` stops. -/
def watch (S : LTS X L) : LTS (Option (X × List Prop)) (Option L) where
  step a s s' := match a, s, s' with
    | some a, some (x, p), some (y, p') => S.step a x y ∧ p' = p.tail
    | none, some _, none => True
    | _, _, _ => False

/-- The present agrees with the next entry of the pattern; after the stop, true. -/
def Fits (C : X → Prop) : Option (X × List Prop) → Prop
  | none => True
  | some (x, p) => p.head? = some (C x)

def stop (w : List L) : List (Option L) := w.map some ++ [none]

theorem run_watch {x : X} {p : List Prop} {w : List L} {s : Option (X × List Prop)} :
    Run (watch S) (some (x, p)) (stop w) s ↔ s = none ∧ ∃ z, Run S x w z := by
  induction w generalizing x p with
  | nil =>
    constructor
    · intro h
      cases h with
      | @cons _ y _ _ _ hs hr =>
        cases hr
        rcases s with _ | s
        · exact ⟨rfl, x, .nil x⟩
        · exact hs.elim
    · rintro ⟨rfl, -⟩
      exact .cons (y := none) trivial (.nil _)
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | @cons _ y _ _ _ hs hr =>
        rcases y with _ | ⟨y, p'⟩
        · exact hs.elim
        · obtain ⟨h, z, hz⟩ := ih.1 hr
          exact ⟨h, z, .cons hs.1 hz⟩
    · rintro ⟨rfl, z, hz⟩
      cases hz with
      | @cons _ y _ _ _ hs hr =>
        exact .cons (y := some (y, p.tail)) ⟨hs, rfl⟩ (ih.2 ⟨rfl, z, hr⟩)

theorem runIn_watch {x : X} {p : List Prop} {w : List L} (hp : p.length = w.length + 1) :
    (∃ s, RunIn (watch S) (Fits C) (some (x, p)) (stop w) s) ↔ CondTrace S C x w p := by
  induction w generalizing x p with
  | nil =>
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hp
    constructor
    · rintro ⟨s, h⟩
      cases h with
      | cons hc _ _ =>
        have : c = C x := by simpa [Fits] using hc
        exact this ▸ .nil x
    · intro h
      cases h
      exact ⟨none, .cons (y := none) (by simp [Fits]) trivial (.nil trivial)⟩
  | cons a w ih =>
    rcases p with _ | ⟨c, p⟩
    · simp at hp
    have hp' : p.length = w.length + 1 := by simpa using hp
    constructor
    · rintro ⟨s, h⟩
      cases h with
      | @cons _ y _ _ _ hc hs hr =>
        rcases y with _ | ⟨y, p'⟩
        · exact hs.elim
        obtain ⟨hs, rfl⟩ := hs
        have e : c = C x := by simpa [Fits] using hc
        exact e ▸ .cons hs ((ih hp').1 ⟨s, hr⟩)
    · intro h
      cases h with
      | @cons _ y _ _ _ hs hr =>
        obtain ⟨s, hs'⟩ := (ih (x := y) hp').2 hr
        exact ⟨s, .cons (y := some (y, p)) (by simp [Fits]) ⟨hs, rfl⟩ hs'⟩

/-- One forcing verdict of the recorder decides one trace. -/
theorem forces_watch_iff {x : X} {v : List Prop} {w : List L} (hv : v.length = w.length + 1) :
    Forces (watch S) (Fits C) (some (x, v)) (stop w) ↔ (∃ z, Run S x w z) ∧ ¬ CondTrace S C x w v := by
  rw [Forces, runIn_watch hv]
  simp only [run_watch]
  constructor
  · rintro ⟨⟨_, _, h⟩, -, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨none, rfl, h⟩, by rintro z ⟨rfl, -⟩; trivial, h'⟩

theorem length_of_condTrace {x : X} {w : List L} {v : List Prop} (h : CondTrace S C x w v) :
    v.length = w.length + 1 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Which words are possible, and which patterns the recorder is forced off, determine every trace. -/
theorem traces_eq_iff (w : List L) :
    traces S C w = traces S' C w ↔
      (∀ x, (∃ z, Run S x w z) ↔ ∃ z, Run S' x w z) ∧
      ∀ x v, v.length = w.length + 1 → (Forces (watch S) (Fits C) (some (x, v)) (stop w) ↔
        Forces (watch S') (Fits C) (some (x, v)) (stop w)) := by
  constructor
  · intro h
    have h' (x v) : CondTrace S C x w v ↔ CondTrace S' C x w v := iff_of_eq (congrFun (congrFun h x) v)
    have he (x) : (∃ z, Run S x w z) ↔ ∃ z, Run S' x w z := by
      rw [exec_iff (C := C), exec_iff (C := C)]; exact exists_congr (h' x)
    exact ⟨he, fun x v hv => by rw [forces_watch_iff hv, forces_watch_iff hv, h', he]⟩
  · rintro ⟨he, hf⟩
    refine (profileEq_iff_eq_of_singletons (𝒮 := Set.range fun v : List Prop => {v})
      (fun v => subset_unionClosure _ ⟨v, rfl⟩) _ _).1 ?_
    rintro x _ ⟨v, rfl⟩
    refine (hits_singleton (traces S C w) x v).trans (Iff.trans ?_ (hits_singleton (traces S' C w) x v).symm)
    by_cases hv : v.length = w.length + 1
    · have := hf x v hv
      rw [forces_watch_iff hv, forces_watch_iff hv, he x] at this
      have a : CondTrace S C x w v → ∃ z, Run S' x w z := fun h => (he x).1 (exec_iff.2 ⟨v, h⟩)
      have b : CondTrace S' C x w v → ∃ z, Run S' x w z := fun h => exec_iff.2 ⟨v, h⟩
      change CondTrace S C x w v ↔ CondTrace S' C x w v
      tauto
    · exact ⟨fun h => (hv (length_of_condTrace h)).elim, fun h => (hv (length_of_condTrace h)).elim⟩

/-! ## Without the recorder, all words together do not suffice -/

/-- From outside the condition, the verdicts see only the endpoints. -/
theorem verdicts_outside {x : X} (hx : ¬ C x) (w : List L) :
    (Permits S C x w ↔ ∃ z, Run S x w z ∧ C z) ∧
      (Forces S C x w ↔ (∃ z, Run S x w z) ∧ ∀ z, Run S x w z → C z) := by
  constructor
  · constructor
    · rintro ⟨u, v, y, z, rfl, h, -, h', hz⟩
      refine ⟨z, ?_, hz⟩
      clear hx
      induction h with
      | nil => exact h'
      | cons hs _ ih => exact .cons hs (ih h')
    · rintro ⟨z, h, hz⟩; exact ⟨[], w, x, z, rfl, .nil x, hx, h, hz⟩
  · refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    rintro ⟨z, hz⟩
    cases hz with
    | nil hC => exact hx hC
    | cons hC _ _ => exact hx hC

def straight : LTS (Fin 5) Unit := ⟨fun _ x y => (x, y) ∈ [((0 : Fin 5), (1 : Fin 5)), (0, 2), (1, 3), (2, 4)]⟩
def crossed : LTS (Fin 5) Unit := ⟨fun _ x y => (x, y) ∈ [((0 : Fin 5), (1 : Fin 5)), (0, 2), (1, 4), (2, 3)]⟩
def Good (x : Fin 5) : Prop := x = 1 ∨ x = 3

theorem run_cons_iff {x z : X} {a : L} {w : List L} : Run S x (a :: w) z ↔ ∃ y, S.step a x y ∧ Run S y w z :=
  ⟨fun h => by cases h with | cons hs hr => exact ⟨_, hs, hr⟩, fun ⟨_, hs, hr⟩ => .cons hs hr⟩
theorem run_nil_iff {x z : X} : Run S x [] z ↔ x = z :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil x⟩

theorem same_ends (w : List Unit) (z : Fin 5) : Run straight 0 w z ↔ Run crossed 0 w z := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩ <;>
    simp [run_cons_iff, run_nil_iff, straight, crossed, or_and_right, exists_or, or_comm]

/-- Same verdicts for every word from `0`, different traces. -/
theorem verdicts_insufficient :
    (∀ w, ((∃ z, Run straight 0 w z) ↔ ∃ z, Run crossed 0 w z) ∧
      (Permits straight Good 0 w ↔ Permits crossed Good 0 w) ∧ (Forces straight Good 0 w ↔ Forces crossed Good 0 w)) ∧
    CondTrace straight Good 0 [(), ()] [False, True, True] ∧ ¬ CondTrace crossed Good 0 [(), ()] [False, True, True] := by
  have h0 : ¬ Good 0 := by simp [Good]
  refine ⟨fun w => ?_, ?_, ?_⟩
  · simp only [(verdicts_outside h0 w).1, (verdicts_outside h0 w).2, same_ends, and_self]
  · have h : CondTrace straight Good 0 [(), ()] [Good 0, Good 1, Good 3] :=
      .cons (by simp [straight]) (.cons (by simp [straight]) (.nil 3))
    simpa [Good] using h
  · intro h
    generalize hv : [False, True, True] = v at h
    cases h with
    | @cons _ y _ _ _ hs hr =>
      cases hr with
      | @cons _ z _ _ _ hs' hr' =>
        cases hr'
        simp only [List.cons.injEq, and_true] at hv
        obtain ⟨-, h1, h2⟩ := hv
        have g1 : Good y := h1 ▸ trivial
        have g2 : Good z := h2 ▸ trivial
        clear h1 h2
        simp only [crossed, Good] at hs hs' g1 g2
        rcases g1 with rfl | rfl <;> rcases g2 with rfl | rfl <;> revert hs hs' <;> decide
end P04
#print axioms P04.verdicts_iff_profileEq
#print axioms P04.traces_eq_iff
#print axioms P04.verdicts_insufficient
