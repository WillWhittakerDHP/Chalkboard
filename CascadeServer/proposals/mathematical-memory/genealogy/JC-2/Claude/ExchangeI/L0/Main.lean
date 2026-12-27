import Mathlib
/-! Lead's informed foundation (JC-2, Claude). A question is a relation between situations and acceptable answers. -/
set_option autoImplicit false
namespace L0
variable {S S' S'' A A' A'' V V' X : Type*}

/-- One answer serves every situation of `Γ`. -/
def Settles (R : S → A → Prop) (Γ : Set S) : Prop := ∃ a, ∀ s ∈ Γ, R s a
/-- A policy that may consult only `O` answers every situation of `Γ`. -/
def Via (O : S → V) (R : S → A → Prop) (Γ : Set S) : Prop := ∃ f : V → A, ∀ s ∈ Γ, R s (f (O s))

theorem via_unit (R : S → A → Prop) (Γ : Set S) : Via (fun _ => ()) R Γ ↔ Settles R Γ :=
  ⟨fun ⟨f, h⟩ => ⟨f (), h⟩, fun ⟨a, h⟩ => ⟨fun _ => a, h⟩⟩
theorem via_id [Nonempty A] (R : S → A → Prop) (Γ : Set S) : Via id R Γ ↔ ∀ s ∈ Γ, ∃ a, R s a := by
  classical
  refine ⟨fun ⟨f, h⟩ s hs => ⟨_, h s hs⟩, fun h => ⟨fun s => if hs : s ∈ Γ then (h s hs).choose else Classical.arbitrary A, ?_⟩⟩
  intro s hs; simpa [hs] using (h s hs).choose_spec
theorem via_iff_cells [Nonempty A] (O : S → V) (R : S → A → Prop) (Γ : Set S) :
    Via O R Γ ↔ ∀ v, Settles R {s ∈ Γ | O s = v} := by
  refine ⟨fun ⟨f, h⟩ v => ⟨f v, fun s hs => hs.2 ▸ h s hs.1⟩, fun h => ?_⟩
  choose f hf using h
  exact ⟨f, fun s hs => hf _ s ⟨hs, rfl⟩⟩
theorem via_coarser {O : S → V} {O' : S → V'} {R : S → A → Prop} {Γ : Set S} (k : V' → V) (hk : ∀ s ∈ Γ, O s = k (O' s))
    (h : Via O R Γ) : Via O' R Γ := let ⟨f, hf⟩ := h; ⟨f ∘ k, fun s hs => by simpa [hk s hs] using hf s hs⟩

/-! Two laws, transport and joint asking, give the law of lasting resolution for any acceptable-answer relation. -/
theorem settles_image (R : S → A → Prop) (f : X → S) (Γ : Set X) :
    Settles R (f '' Γ) ↔ Settles (fun x => R (f x)) Γ := by simp [Settles]
theorem settles_all {I : Type*} {B : I → Type*} (R : ∀ i, S → B i → Prop) (Γ : Set S) :
    (∀ i, Settles (R i) Γ) ↔ Settles (fun s (a : ∀ i, B i) => ∀ i, R i s (a i)) Γ :=
  ⟨fun h => ⟨fun i => (h i).choose, fun s hs i => (h i).choose_spec s hs⟩, fun ⟨a, h⟩ i => ⟨a i, fun s hs => h s hs i⟩⟩
theorem lasting {W : Type*} (act : W → S → S) (R : S → A → Prop) (Γ : Set S) :
    (∀ w, Settles R (act w '' Γ)) ↔ Settles (fun s (g : W → A) => ∀ w, R (act w s) (g w)) Γ := by
  simp only [settles_image]; exact settles_all _ Γ

/-! Reductions: `R` reduces to `R'` along `f`, translating answers back while consulting `O`. -/
def Red (O : S → V) (R : S → A → Prop) (R' : S' → A' → Prop) (f : S → S') : Prop :=
  ∃ g : V → A' → A, ∀ s a', R' (f s) a' → R s (g (O s) a')

/-- The maps that carry settledness back, on every state at once, are exactly the reductions. -/
theorem red_iff (O : S → V) (R : S → A → Prop) (R' : S' → A' → Prop) (f : S → S') :
    Red O R R' f ↔ ∀ Γ, Settles R' (f '' Γ) → Via O R Γ := by
  constructor
  · rintro ⟨g, h⟩ Γ ⟨a', ha⟩
    exact ⟨fun v => g v a', fun s hs => h s a' (ha _ ⟨s, hs, rfl⟩)⟩
  · intro h
    choose g hg using fun a' => h {s | R' (f s) a'} ⟨a', by rintro _ ⟨s, hs, rfl⟩; exact hs⟩
    exact ⟨fun v a' => g a' v, fun s a' hs => hg a' s hs⟩
theorem Red.comp {O : S → V} {O' : S' → V'} {R : S → A → Prop} {R' : S' → A' → Prop} {R'' : S'' → A'' → Prop} {f : S → S'} {f' : S' → S''}
    (h : Red O R R' f) (h' : Red O' R' R'' f') : Red (fun s => (O s, O' (f s))) R R'' (f' ∘ f) :=
  let ⟨g, hg⟩ := h; let ⟨g', hg'⟩ := h'; ⟨fun v a => g v.1 (g' v.2 a), fun s a hs => hg s _ (hg' _ a hs)⟩
theorem Red.via {O : S → V} {O' : S' → V'} {R : S → A → Prop} {R' : S' → A' → Prop} {f : S → S'} {Γ : Set S}
    (h : Red O R R' f) (h' : Via O' R' (f '' Γ)) : Via (fun s => (O s, O' (f s))) R Γ :=
  let ⟨g, hg⟩ := h; let ⟨p, hp⟩ := h'; ⟨fun v => g v.1 (p v.2), fun s hs => hg s _ (hp _ ⟨s, hs, rfl⟩)⟩

/-- Consulting is not free: a reduction that consults the situation need not come from one that consults nothing. -/
theorem consult_needed : ∃ (R : Bool → Bool → Prop) (R' : Bool → Unit → Prop), Red id R R' id ∧ ∀ f, ¬ Red (fun _ => ()) R R' f :=
  ⟨fun s a => s = a, fun _ _ => True, ⟨fun s _ => s, fun _ _ _ => rfl⟩, fun f ⟨g, h⟩ => by
    have h1 := h true () trivial; have h2 := h false () trivial; simp_all⟩

/-! Relational reports: a situation may allow several reports or none. -/
theorem reports_iff [Nonempty A] (P : S → V → Prop) (R : S → A → Prop) (Γ : Set S) :
    (∃ f : V → A, ∀ s ∈ Γ, ∀ v, P s v → R s (f v)) ↔ ∀ v, Settles R {s ∈ Γ | P s v} := by
  constructor
  · rintro ⟨f, h⟩ v; exact ⟨f v, fun s hs => h s hs.1 v hs.2⟩
  · intro h; choose f hf using h; exact ⟨f, fun s hs v hv => hf v s ⟨hs, hv⟩⟩

/-! Withdrawal. Situations left open do not determine what is left after a ground goes; a ledger of grounds does. -/
def open' (L : Finset (Fin 2 × Bool)) : Set Bool := {b | ∀ c ∈ L, c.2 = b}
def withdraw (i : Fin 2) (L : Finset (Fin 2 × Bool)) := L.filter (·.1 ≠ i)
theorem withdrawal_not_from_open : ¬ ∃ F : Set Bool → Set Bool, ∀ L, open' (withdraw 0 L) = F (open' L) := by
  rintro ⟨F, h⟩
  have a := h {(0, true)}; have b := h {(0, true), (1, true)}
  have e : open' {(0, true)} = open' {(0, true), (1, true)} := by ext b; simp [open']
  rw [e, ← b] at a
  have : false ∈ open' (withdraw 0 {(0, true)}) := by
    have : withdraw 0 {(0, true)} = ∅ := by decide
    simp [this, open']
  rw [a] at this
  have hw : withdraw 0 {(0, true), (1, true)} = {(1, true)} := by decide
  simp [hw, open'] at this
/-- What must be kept to follow every later act is exactly the kernel of the joint future question. -/
theorem future_kernel {W : Type*} (act : W → S → S) (q : S → A) (r : S → V) :
    (∀ w, ∃ F : V → A, ∀ s, q (act w s) = F (r s)) ↔ ∃ F : V → W → A, ∀ s w, q (act w s) = F (r s) w :=
  ⟨fun h => ⟨fun v w => (h w).choose v, fun s w => (h w).choose_spec s⟩, fun ⟨F, h⟩ w => ⟨(F · w), fun s => h s w⟩⟩
end L0
#print axioms L0.lasting
#print axioms L0.red_iff
#print axioms L0.via_iff_cells
#print axioms L0.withdrawal_not_from_open
#print axioms L0.consult_needed
