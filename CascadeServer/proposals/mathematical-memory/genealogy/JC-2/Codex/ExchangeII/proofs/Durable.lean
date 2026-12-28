import Base

namespace Trial.Durable
variable {X Y E Z : Type}

/-- Record labels are arbitrary. Equality of labels gives a setoid. -/
def kernel (q : X → Z) : Setoid X :=
  ⟨fun x y => q x = q y, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

/-- Conversely, the predicate describing one's class is a record label. -/
theorem labels (R : Setoid X) (x y : X) :
    (kernel R.r).r x y ↔ R.r x y := by
  change R.r x = R.r y ↔ _
  constructor
  · intro h
    rw [h]
    exact R.refl y
  · intro h
    exact funext fun z => propext ⟨R.trans (R.symm h), R.trans h⟩

variable (A : X → Y → Prop) (d : E → X → X)

def Total := ∀ x, ∃ a, A x a
def Sufficient (R : Setoid X) :=
  ∀ x w, ∃ a, ∀ y, R.r x y → A (walk d w y) a

theorem groups (R : Setoid X) : Sufficient A d R ↔
    ∀ s : X → Prop, (∃ x, s x) → (∀ x y, s x → s y → R.r x y) →
      ∀ w, common (fun x => A (walk d w x)) s := by
  constructor
  · rintro h s ⟨x,hx⟩ hs w
    obtain ⟨a,ha⟩ := h x w
    exact ⟨a, fun y hy => ha y (hs x y hx hy)⟩
  · intro h x
    exact h (R.r x) ⟨x,R.refl x⟩ (fun _ _ hy hz => R.trans (R.symm hy) hz)

def Coarsest (R : Setoid X) :=
  Sufficient A d R ∧ ∀ S, Sufficient A d S → ∀ x y, S.r x y → R.r x y

def Edge (x y : X) :=
  ∀ w, ∃ a, A (walk d w x) a ∧ A (walk d w y) a

inductive Path : X → X → Prop
  | edge {x y} : Edge A d x y → Path x y
  | refl (x) : Path x x
  | symm {x y} : Path x y → Path y x
  | trans {x y z} : Path x y → Path y z → Path x z

def components : Setoid X :=
  ⟨Path A d, ⟨Path.refl, Path.symm, Path.trans⟩⟩

@[instance_reducible] noncomputable def pair (x y : X) := by classical exact kernel (fun z => if z = y then x else z)

theorem pair_ok (t : Total A) {x y : X} (e : Edge A d x y) :
    Sufficient A d (pair x y) := by
  classical
  intro z w
  by_cases h : z = x ∨ z = y
  · obtain ⟨a,hx,hy⟩ := e w
    refine ⟨a, fun u hu => ?_⟩
    change (if z = y then x else z) = (if u = y then x else u) at hu
    by_cases k : u = y
    · exact k.symm ▸ hy
    rw [ite_eq_right k] at hu
    suffices x = u by rw [← this]; exact hx
    split at hu
    · exact hu
    · exact (h.resolve_right (by assumption)).symm.trans hu
  · obtain ⟨a,ha⟩ := t (walk d w z)
    refine ⟨a, fun u hu => ?_⟩
    change (if z = y then x else z) = (if u = y then x else u) at hu
    rw [ite_eq_right (fun k => h (.inr k))] at hu
    split at hu
    · exact (h (.inl hu)).elim
    · rw [← hu]; exact ha

theorem forced (t : Total A) {R : Setoid X} (h : Coarsest A d R) {x y : X}
    (p : Path A d x y) : R.r x y := by
  classical
  induction p with
  | @edge x y e =>
    apply h.2 _ (pair_ok A d t e) x y
    change (if x = y then x else x) = (if y = y then x else y)
    simp
  | refl x => exact R.refl x
  | symm _ ih => exact R.symm ih
  | trans _ _ ih ij => exact R.trans ih ij

theorem criterion (t : Total A) :
    (∃ R, Coarsest A d R) ↔ Sufficient A d (components A d) := by
  constructor
  · rintro ⟨R,h⟩ x w
    obtain ⟨a,ha⟩ := h.1 x w
    exact ⟨a, fun y p => ha y (forced A d t h p)⟩
  · intro h
    refine ⟨_,h,fun S hs x y hxy => Path.edge ?_⟩
    intro w
    obtain ⟨a,ha⟩ := hs x w
    exact ⟨a,ha x (S.refl x),ha y hxy⟩

theorem stable (w : List E) {x y : X} (p : Path A d x y) :
    Path A d (walk d w x) (walk d w y) := by
  induction p with
  | edge h =>
    apply Path.edge
    intro v
    simpa [walk,List.foldl_append] using h (w ++ v)
  | refl _ => exact Path.refl _
  | symm _ ih => exact Path.symm ih
  | trans _ _ ih ij => exact Path.trans ih ij

theorem empty_test (t : Total A) :
    (∃ R, Coarsest A d R) ↔ ∀ x, common A (Path A d x) := by
  rw [criterion A d t]
  constructor
  · exact fun h x => h x []
  · intro h x w
    obtain ⟨a,ha⟩ := h (walk d w x)
    exact ⟨a,fun y p => ha _ (stable A d w p)⟩

def idle : Empty → X → X := Empty.elim

theorem static_record (R : Setoid X) :
    Sufficient A idle R ↔ ∀ x, common A (R.r x) := by
  constructor
  · exact fun h x => h x []
  · rintro h x (_ | ⟨e,_⟩)
    · exact h x
    · cases e

theorem static_edge (x y : X) :
    Edge A idle x y ↔ ∃ a, A x a ∧ A y a := by
  constructor
  · exact fun h => h []
  · rintro h (_ | ⟨e,_⟩)
    · exact h
    · cases e

theorem static_implies_dynamic (t : Total A) (h : ∃ R, Coarsest A idle R) :
    ∃ R, Coarsest A d R := by
  rw [empty_test A d t]
  intro x
  obtain ⟨a,ha⟩ := (empty_test A idle t).mp h x
  refine ⟨a,fun y p => ha y ?_⟩
  clear ha
  induction p with
  | edge e => exact Path.edge ((static_edge A _ _).mpr (e []))
  | refl _ => exact Path.refl _
  | symm _ ih => exact Path.symm ih
  | trans _ _ ih ij => exact Path.trans ih ij
end Trial.Durable

namespace Trial.Durable.Example
inductive World where
  | first | middle | last
open World
def allowed : World → Bool → Prop
  | first, b => b = false
  | middle, _ => True
  | last, b => b = true

def swap (_ : Unit) : World → World
  | first => middle
  | middle => first
  | last => last

theorem total : Total allowed := by
  intro x
  cases x
  · exact ⟨false,rfl⟩
  · exact ⟨false,trivial⟩
  · exact ⟨true,rfl⟩

theorem no_static : ¬ ∃ R, Coarsest allowed idle R := by
  intro h
  obtain ⟨a,ha⟩ := (empty_test allowed idle total).mp h first
  have p : Path allowed idle first last :=
    .trans (y := middle)
      (.edge ((static_edge allowed _ _).mpr ⟨false,rfl,trivial⟩))
      (.edge ((static_edge allowed _ _).mpr ⟨true,trivial,rfl⟩))
  have hf : a = false := ha first (.refl _)
  have ht : a = true := ha last p
  exact Bool.false_ne_true (hf.symm.trans ht)

def label : World → Bool
  | last => true
  | _ => false

theorem separates {x y} (h : Edge allowed swap x y) : label x = label y := by
  obtain ⟨a,ha,ka⟩ := h []
  obtain ⟨b,hb,kb⟩ := h [()]
  cases x <;> cases y <;> simp_all [walk,swap,allowed,label]

theorem dynamic : ∃ R, Coarsest allowed swap R := by
  apply (empty_test allowed swap total).mpr
  intro x
  refine ⟨label x,fun y p => ?_⟩
  have eq : label x = label y := by
    induction p with
    | edge h => exact separates h
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ij => exact ih.trans ij
  rw [eq]
  cases y <;> simp [allowed,label]
end Trial.Durable.Example

namespace Trial.Durable.Example
open World

/-- Each world forbids precisely its own label. -/
def triangle (x y : World) := x ≠ y

theorem complete (x y : World) : Edge triangle idle x y := by
  apply (static_edge triangle x y).mpr
  cases x <;> cases y <;>
    first | (exists first; simp [triangle]; done)
          | (exists middle; simp [triangle]; done)
          | (exists last; simp [triangle]; done)

theorem complete_fails : ¬ ∃ R, Coarsest triangle idle R := by
  have t : Total triangle := by
    intro x
    obtain ⟨a,h,_⟩ := complete x x []
    exact ⟨a,h⟩
  intro h
  obtain ⟨a,ha⟩ := (empty_test triangle idle t).mp h first
  exact ha a (.edge (complete first a)) rfl
end Trial.Durable.Example
