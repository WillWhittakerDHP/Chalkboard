import CascadeMemory.Organization.Supplier.ModesNotFromAtoms
import CascadeMemory.State.Present.OrganizationModes

/-!
# What two bearers can reach at once

Two bearers reach a whole at once if they do so on disjoint sets of edges (`CarriesBoth`). Readings of one bearer at a
time do not settle this (`Examples.SharedLoad.same_readings_different_joint`), but the joint readings of pairs obey a
law about three.

* **Exchange** (`carriesBoth_exchange`). If `b` and `d` can reach the whole at once, then any `c` that reaches it can
  do so at once with `d` or at once with `b`. So among the bearers that reach a whole, not reaching it at once is
  transitive. The law is one about walks in any relation (`exists_disjoint_exchange`): follow the walk of `c` until it
  meets one of the two others and go on along that one.
* **No further law** (`exists_org_carriesBoth_iff`). On finitely many bearers, a relation is that of reaching some
  whole of some well-formed organization at once, all of them reaching it, exactly when it is symmetric and obeys the
  exchange.
* **A conflict of three** (`Examples.minimal_conflict`). Three joint readings of three bearers that reach a whole can
  be such that some organization gives any two of them and none gives all three.
-/

set_option autoImplicit false

namespace Cascade.State.Present.JointReach

open Relation (ReflTransGen)
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Modes
open Cascade.Organization.Supplier.Realization (constituentOf_iff)
open Cascade.Organization.Supplier.ModesNotFromAtoms (flat)
open OrganizationModes OrganizationModes.Examples.SharedLoad

/-! ## Walks in a relation -/

theorem exists_disjoint_exchange {V : Type*} {E F G : V → V → Prop} {b c d x : V} (hF : F ≤ E) (hG : G ≤ E)
    (hd : ∀ u v, F u v → ¬ G u v) (hb : ReflTransGen F b x) (hdx : ReflTransGen G d x) (hc : ReflTransGen E c x) :
    ∃ H ≤ E, ReflTransGen H c x ∧ ((∃ G' ≤ G, (∀ u v, H u v → ¬ G' u v) ∧ ReflTransGen G' d x) ∨
      ∃ F' ≤ F, (∀ u v, H u v → ¬ F' u v) ∧ ReflTransGen F' b x) := by
  -- the links of `P` from which `P` goes on to `x`
  let T (P : V → V → Prop) (u v : V) : Prop := P u v ∧ ReflTransGen P v x
  have trim {P : V → V → Prop} {a : V} (h : ReflTransGen P a x) : ReflTransGen (T P) a x := by
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h h' ih => exact .head ⟨h, h'⟩ ih
  have key : ReflTransGen (fun u v => E u v ∧ ¬ T G u v) c x ∨ ReflTransGen (fun u v => E u v ∧ ¬ T F u v) c x := by
    induction hc using ReflTransGen.head_induction_on with
    | refl => exact .inl .refl
    | @head u v h _ ih =>
      by_cases h1 : T G u v
      · exact .inr (ReflTransGen.mono (r := G) (fun _ _ g => ⟨hG _ _ g, fun f => hd _ _ f.1 g⟩) _ _ (.head h1.1 h1.2))
      by_cases h2 : T F u v
      · exact .inl (ReflTransGen.mono (r := F) (fun _ _ f => ⟨hF _ _ f, fun g => hd _ _ f g.1⟩) _ _ (.head h2.1 h2.2))
      · exact ih.imp (.head ⟨h, h1⟩) (.head ⟨h, h2⟩)
  rcases key with h | h
  · exact ⟨_, fun _ _ h => h.1, h, .inl ⟨T G, fun _ _ h => h.1, fun _ _ h => h.2, trim hdx⟩⟩
  · exact ⟨_, fun _ _ h => h.1, h, .inr ⟨T F, fun _ _ h => h.1, fun _ _ h => h.2, trim hb⟩⟩

/-! ## Two bearers of an organization -/

theorem reaches_iff {O : Org} {E : List (Fin O.n × Fin O.n)} {b X : ℕ} (hX : X < O.n) :
    (∃ ℓ, (inMode O E).atoms.reaches b X ℓ) ↔
      ∃ a, ConstituentOf O.H O.μ a b ∧ ReflTransGen (fun u v => (u, v) ∈ E) a ⟨X, hX⟩ := by
  have e : effective (N := Fin O.n) ⟨⟨fun u v => (u, v) ∈ E⟩, fun _ _ => true⟩ = fun u v => (u, v) ∈ E := by
    funext u v; exact propext ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  rw [exists_reaches_iff (O := O) (E := E) (p := ⟨⟨fun u v => (u, v) ∈ E⟩, fun _ _ => true⟩)
    fun u v => iff_of_eq (congrFun (congrFun e u) v)]
  exact ⟨fun ⟨_, a, h, h'⟩ => ⟨a, h, e ▸ h'⟩, fun ⟨a, h, h'⟩ => ⟨hX, a, h, e.symm ▸ h'⟩⟩

/-- Two disjoint modes can keep their walks and use the larger of the two step bounds.
Only the inequality on each walk length changes. No well-formedness assumption is needed. -/
theorem carriesBoth_max {O : Org} {E E₁ E₂ : List (Fin O.n × Fin O.n)} {b c X ℓ ℓ' : ℕ}
    (h1 : E₁ ⊆ E) (h2 : E₂ ⊆ E) (hd : ∀ e ∈ E₁, e ∉ E₂)
    (r1 : (inMode O E₁).atoms.reaches b X ℓ) (r2 : (inMode O E₂).atoms.reaches c X ℓ') :
    CarriesBoth O E b c X (max ℓ ℓ') := by
  have up {P : Org} {d i j : ℕ} (h : i ≤ j) (r : P.atoms.reaches d X i) : P.atoms.reaches d X j := by
    obtain ⟨hx, y, a, hy, hb, hs, k, hk, hw⟩ := r
    exact ⟨hx, y, a, hy, hb, hs, k, hk.trans h, hw⟩
  exact ⟨E₁, E₂, h1, h2, hd,
    up (P := inMode O E₁) (d := b) (le_max_left ℓ ℓ') r1,
    up (P := inMode O E₂) (d := c) (le_max_right ℓ ℓ') r2⟩

theorem exists_carriesBoth_iff {O : Org} {E : List (Fin O.n × Fin O.n)} {b b' X : ℕ}
    (hX : X < O.n) : (∃ ℓ, CarriesBoth O E b b' X ℓ) ↔
      ∃ a a', ConstituentOf O.H O.μ a b ∧ ConstituentOf O.H O.μ a' b' ∧ ∃ F G : Fin O.n → Fin O.n → Prop,
        (∀ u v, F u v → (u, v) ∈ E) ∧ (∀ u v, G u v → (u, v) ∈ E) ∧ (∀ u v, F u v → ¬ G u v) ∧
          ReflTransGen F a ⟨X, hX⟩ ∧ ReflTransGen G a' ⟨X, hX⟩ := by
  classical
  constructor
  · rintro ⟨ℓ, E₁, E₂, h1, h2, hd, r1, r2⟩
    obtain ⟨a, ha, r1⟩ := (reaches_iff hX).1 ⟨ℓ, r1⟩
    obtain ⟨a', ha', r2⟩ := (reaches_iff hX).1 ⟨ℓ, r2⟩
    exact ⟨a, a', ha, ha', _, _, fun _ _ h => h1 h, fun _ _ h => h2 h, fun _ _ h => hd _ h, r1, r2⟩
  · rintro ⟨a, a', ha, ha', F, G, hF, hG, hd, r1, r2⟩
    have mem (P : Fin O.n → Fin O.n → Prop) (hP : ∀ u v, P u v → (u, v) ∈ E) (u v) :
        (u, v) ∈ E.filter (fun e => P e.1 e.2) ↔ P u v := by simpa using hP u v
    obtain ⟨ℓ, r1⟩ := (reaches_iff (E := E.filter fun e => F e.1 e.2) hX).2
      ⟨a, ha, by simpa only [mem F hF] using r1⟩
    obtain ⟨ℓ', r2⟩ := (reaches_iff (E := E.filter fun e => G e.1 e.2) hX).2
      ⟨a', ha', by simpa only [mem G hG] using r2⟩
    exact ⟨max ℓ ℓ', carriesBoth_max (O := O) (E := E)
      (E₁ := E.filter fun e => F e.1 e.2) (E₂ := E.filter fun e => G e.1 e.2)
      (fun _ h => (List.mem_filter.1 h).1) (fun _ h => (List.mem_filter.1 h).1)
      (fun ⟨u, v⟩ h h' => hd u v ((mem F hF u v).1 h) ((mem G hG u v).1 h')) r1 r2⟩

theorem carriesBoth_symm {O : Org} {E : List (Fin O.n × Fin O.n)} {b b' X ℓ : ℕ} (h : CarriesBoth O E b b' X ℓ) :
    CarriesBoth O E b' b X ℓ :=
  let ⟨E₁, E₂, h1, h2, hd, r1, r2⟩ := h
  ⟨E₂, E₁, h2, h1, fun e h h' => hd e h' h, r2, r1⟩

theorem carriesBoth_exchange {O : Org} {E : List (Fin O.n × Fin O.n)} {b c d X : ℕ}
    (h : ∃ ℓ, CarriesBoth O E b d X ℓ) (hc : ∃ ℓ, (inMode O E).atoms.reaches c X ℓ) :
    (∃ ℓ, CarriesBoth O E c d X ℓ) ∨ ∃ ℓ, CarriesBoth O E c b X ℓ := by
  have hX : X < O.n := hc.elim fun _ h => h.1
  obtain ⟨a, a', ha, ha', F, G, hF, hG, hd, r1, r2⟩ := (exists_carriesBoth_iff (O := O) (E := E) hX).1 h
  obtain ⟨m, hm, r⟩ := (reaches_iff hX).1 hc
  obtain ⟨H, hH, h1, ⟨G', h2, h3, h4⟩ | ⟨F', h2, h3, h4⟩⟩ := exists_disjoint_exchange hF hG hd r1 r2 r
  · exact .inl ((exists_carriesBoth_iff (O := O) (E := E) hX).2
      ⟨m, a', hm, ha', H, G', hH, fun u v h => hG u v (h2 u v h), h3, h1, h4⟩)
  · exact .inr ((exists_carriesBoth_iff (O := O) (E := E) hX).2
      ⟨m, a, hm, ha, H, F', hH, fun u v h => hF u v (h2 u v h), h3, h1, h4⟩)

/-! ## No further law -/

private theorem flat_wellFormed {n : ℕ} {μ : Fin n → List ℕ} {E : List (Fin n × Fin n)}
    (h : ∀ x y, x ≠ y → ∀ b ∈ μ x, b ∉ μ y) : (flat n μ E).wellFormed = true := by
  have hc : (flat n μ E).H.acyclicCheck = true := (flat n μ E).H.check_of_acyclic
    ((flat n μ E).H.acyclic_of_rank (r := fun _ => 0) fun _ _ h => absurd h List.not_mem_nil)
  simp only [Org.wellFormed, Bool.and_eq_true, disjointSource, decide_eq_true_eq]
  refine ⟨⟨hc, fun _ _ h => absurd h List.not_mem_nil⟩, ?_⟩
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [Bool.or_eq_true]
    exact .inr (List.all_eq_true.2 fun b hb => decide_eq_true (h x y hxy b hb))

private theorem flat_constituent {n : ℕ} {μ : Fin n → List ℕ} {E : List (Fin n × Fin n)} {a : Fin n} {b : ℕ} :
    ConstituentOf (flat n μ E).H (flat n μ E).μ a b ↔ b ∈ μ a :=
  (constituentOf_iff _ _ _ _).trans
    ⟨fun h => h.elim And.right fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun h => .inl ⟨rfl, h⟩⟩

private theorem to_zero {n : ℕ} {F : Fin (n + 1) → Fin (n + 1) → Prop} (hF : ∀ u v, F u v → u ≠ 0 ∧ v = 0)
    {a : Fin (n + 1)} : ReflTransGen F a 0 ↔ a = 0 ∨ F a 0 := by
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with rfl | ⟨v, hv, -⟩
    · exact .inl rfl
    · obtain rfl := (hF _ _ hv).2; exact .inr hv
  · rintro (rfl | h)
    exacts [.refl, .single h]

theorem exists_org_carriesBoth {B : Finset ℕ} {J : ℕ → ℕ → Prop} (sym : ∀ b ∈ B, ∀ c ∈ B, J b c → J c b)
    (law : ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, J b d → J c d ∨ J c b) :
    ∃ O : Org, O.wellFormed = true ∧ ∀ b ∈ B, (∃ ℓ, O.atoms.reaches b 0 ℓ) ∧
      ∀ c ∈ B, ((∃ ℓ, CarriesBoth O O.H.edge b c 0 ℓ) ↔ J b c) := by
  classical
  -- a bearer carried with itself lies in the whole, the others in a blob for each class of bearers not carried together
  let rep : ℕ → ℕ := fun b => if h : ∃ c, c ∈ B ∧ ¬ J b c then Nat.find h else 0
  have rep_mem : ∀ {b}, b ∈ B → ¬ J b b → rep b ∈ B ∧ ¬ J b (rep b) := fun {b} hb h => by
    have e : ∃ c, c ∈ B ∧ ¬ J b c := ⟨b, hb, h⟩
    simp only [rep, dite_eq_left e]; exact Nat.find_spec e
  have same : ∀ {b c}, b ∈ B → c ∈ B → ¬ J b b → ¬ J c c → (rep b = rep c ↔ ¬ J b c) := fun {b c} hb hc h h' => by
    constructor
    · intro e hj
      have h1 := (rep_mem hb h).2
      have h2 := rep_mem hc h'
      rw [e] at h1
      exact (law b hb _ h2.1 c hc hj).elim (fun k => h2.2 (sym _ h2.1 _ hc k)) fun k => h1 (sym _ h2.1 _ hb k)
    · intro hj
      have : ∀ c', (c' ∈ B ∧ ¬ J b c') ↔ (c' ∈ B ∧ ¬ J c c') := fun c' => and_congr_right fun hc' =>
        not_congr ⟨fun k => (law b hb c hc c' hc' k).resolve_right fun k => hj (sym _ hc _ hb k),
          fun k => (law c hc b hb c' hc' k).resolve_right hj⟩
      simp only [rep, this]
  let n := B.sup id + 1
  let μ : Fin (n + 1) → List ℕ := fun x => if x = 0 then B.toList.filter fun b => J b b
    else B.toList.filter fun b => ¬ J b b ∧ rep b + 1 = x.val
  let E : List (Fin (n + 1) × Fin (n + 1)) := (List.finRange n).map fun i => (i.succ, 0)
  have memE : ∀ u v, (u, v) ∈ E ↔ u ≠ 0 ∧ v = 0 := fun u v => by
    simp only [E, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨h1 ▸ Fin.succ_ne_zero i, h2.symm⟩, fun ⟨h1, h2⟩ =>
      ⟨u.pred h1, Fin.succ_pred u h1, h2.symm⟩⟩
  have memμ : ∀ {x b}, b ∈ μ x ↔ b ∈ B ∧ ((x = 0 ∧ J b b) ∨ (x ≠ 0 ∧ ¬ J b b ∧ rep b + 1 = x.val)) := fun {x b} => by
    by_cases hx : x = 0 <;> simp [μ, hx]
  have uniq : ∀ x y, x ≠ y → ∀ b ∈ μ x, b ∉ μ y := fun x y hne b h h' => by
    rcases (memμ.1 h).2 with ⟨rfl, k⟩ | ⟨h1, k, e⟩ <;> rcases (memμ.1 h').2 with ⟨rfl, k'⟩ | ⟨h1', k', e'⟩
    exacts [hne rfl, k' k, k k', hne (Fin.ext (e.symm.trans e'))]
  have place : ∀ {b}, b ∈ B → ∃ x, b ∈ μ x := fun {b} hb => by
    by_cases h : J b b
    · exact ⟨0, memμ.2 ⟨hb, .inl ⟨rfl, h⟩⟩⟩
    · have := Finset.le_sup (f := id) (rep_mem hb h).1
      refine ⟨⟨rep b + 1, by simp only [n, id] at this ⊢; omega⟩, memμ.2 ⟨hb, .inr ⟨?_, h, rfl⟩⟩⟩
      exact fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero _)
  have w : (flat (n + 1) μ E).wellFormed = true := flat_wellFormed uniq
  refine ⟨flat (n + 1) μ E, w, fun b hb => ⟨?_, fun c hc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := place hb
    refine (reaches_iff (O := flat (n + 1) μ E) (E := E) (Nat.succ_pos n)).2 ⟨x, flat_constituent.2 hx, ?_⟩
    refine (to_zero (F := fun u v => (u, v) ∈ E) fun u v => (memE u v).1).2 ?_
    exact or_iff_not_imp_left.2 fun h => (memE x 0).2 ⟨h, rfl⟩
  · refine (exists_carriesBoth_iff (O := flat (n + 1) μ E) (E := E) (Nat.succ_pos n)).trans
      ⟨?_, fun hj => ?_⟩
    · rintro ⟨a, a', ha, ha', F, G, hF, hG, hd, r1, r2⟩
      have ha := (memμ.1 (flat_constituent.1 ha)).2
      have ha' := (memμ.1 (flat_constituent.1 ha')).2
      have r1 := (to_zero fun u v h => (memE u v).1 (hF u v h)).1 r1
      have r2 := (to_zero fun u v h => (memE u v).1 (hG u v h)).1 r2
      rcases ha with ⟨-, k⟩ | ⟨h1, k, e⟩
      · exact (law b hb c hc b hb k).elim (sym _ hc _ hb) (sym _ hc _ hb)
      rcases ha' with ⟨-, k'⟩ | ⟨h1', k', e'⟩
      · exact (law c hc b hb c hc k').elim id id
      by_contra hn
      obtain rfl : a = a' := Fin.ext (by rw [← e, ← e', (same hb hc k k').2 hn])
      exact hd _ _ (r1.resolve_left h1) (r2.resolve_left h1')
    · obtain ⟨x, hx⟩ := place hb
      obtain ⟨y, hy⟩ := place hc
      refine ⟨x, y, flat_constituent.2 hx, flat_constituent.2 hy, fun u v => (u, v) ∈ E ∧ u = x,
        fun u v => (u, v) ∈ E ∧ u = y, fun _ _ h => h.1, fun _ _ h => h.1, ?_, ?_, ?_⟩
      · rintro u v ⟨h, rfl⟩ ⟨-, rfl⟩
        have hu := ((memE _ _).1 h).1
        obtain ⟨-, k, e⟩ := (memμ.1 hx).2.resolve_left fun h => hu h.1
        obtain ⟨-, k', e'⟩ := (memμ.1 hy).2.resolve_left fun h => hu h.1
        exact (same hb hc k k').1 (by omega) hj
      · exact (to_zero (F := fun u v => (u, v) ∈ E ∧ u = x) fun u v h => (memE u v).1 h.1).2
          (or_iff_not_imp_left.2 fun h => ⟨(memE x 0).2 ⟨h, rfl⟩, rfl⟩)
      · exact (to_zero (F := fun u v => (u, v) ∈ E ∧ u = y) fun u v h => (memE u v).1 h.1).2
          (or_iff_not_imp_left.2 fun h => ⟨(memE y 0).2 ⟨h, rfl⟩, rfl⟩)

theorem exists_org_carriesBoth_iff {B : Finset ℕ} {J : ℕ → ℕ → Prop} :
    (∃ (O : Org) (X : ℕ), O.wellFormed = true ∧ ∀ b ∈ B, (∃ ℓ, O.atoms.reaches b X ℓ) ∧
      ∀ c ∈ B, ((∃ ℓ, CarriesBoth O O.H.edge b c X ℓ) ↔ J b c)) ↔
      (∀ b ∈ B, ∀ c ∈ B, J b c → J c b) ∧ ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, J b d → J c d ∨ J c b := by
  refine ⟨fun ⟨O, X, _, h⟩ => ⟨fun b hb c hc hj => ?_, fun b hb c hc d hd hj => ?_⟩, fun ⟨sym, law⟩ =>
    (exists_org_carriesBoth sym law).imp fun _ h => ⟨0, h⟩⟩
  · exact ((h c hc).2 b hb).1 ((((h b hb).2 c hc).2 hj).imp fun _ => carriesBoth_symm)
  · exact (carriesBoth_exchange (O := O) (E := O.H.edge) (((h b hb).2 d hd).2 hj) (h c hc).1).imp
      ((h c hc).2 d hd).1 ((h c hc).2 b hb).1

namespace Examples

theorem minimal_conflict :
    let r : List ((ℕ × ℕ) × Bool) := [((0, 1), true), ((0, 2), false), ((1, 2), false)]
    let Fits (O : Org) (s : List ((ℕ × ℕ) × Bool)) : Prop := O.wellFormed = true ∧
      (∀ b ∈ [0, 1, 2], ∃ ℓ, O.atoms.reaches b 0 ℓ) ∧
        ∀ e ∈ s, ((∃ ℓ, CarriesBoth O O.H.edge e.1.1 e.1.2 0 ℓ) ↔ e.2 = true)
    (∀ e ∈ r, ∃ O, Fits O (r.erase e)) ∧ ¬ ∃ O, Fits O r := by
  intro r Fits
  have ex (cl : ℕ → ℕ) (s : List ((ℕ × ℕ) × Bool)) (hs : ∀ e ∈ s, e ∈ r ∧ (cl e.1.1 ≠ cl e.1.2 ↔ e.2 = true)) :
      ∃ O, Fits O s := by
    obtain ⟨O, w, h⟩ := exists_org_carriesBoth (B := {0, 1, 2}) (J := fun b c => cl b ≠ cl c)
      (fun _ _ _ _ => Ne.symm) (fun b _ c _ d _ h => by by_contra! hn; exact h (hn.2.symm.trans hn.1))
    refine ⟨O, w, fun b hb => (h b (by simpa using hb)).1, fun e he => ?_⟩
    have hr : ∀ e ∈ r, e.1.1 ∈ ({0, 1, 2} : Finset ℕ) ∧ e.1.2 ∈ ({0, 1, 2} : Finset ℕ) := by decide
    exact ((h _ (hr e (hs e he).1).1).2 _ (hr e (hs e he).1).2).trans (hs e he).2
  refine ⟨?_, fun ⟨O, _, hO, h⟩ => ?_⟩
  · simp only [r, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ex (fun _ => 0) _ (by decide), ex (fun b => if b = 0 then 0 else 1) _ (by decide),
      ex (fun b => if b = 1 then 1 else 0) _ (by decide)⟩
  · simp only [r, List.forall_mem_cons, iff_true, Bool.false_eq_true, iff_false] at h
    exact (carriesBoth_exchange (O := O) (E := O.H.edge) h.1 (hO 2 (by simp))).elim
      (fun k => h.2.2.1 (k.imp fun _ => carriesBoth_symm))
      fun k => h.2.1 (k.imp fun _ => carriesBoth_symm)

end Examples

end Cascade.State.Present.JointReach

-- Second candidate module

/-!
# What a set of bearers can reach at once

A set of bearers reaches a whole at once if each member does so on edges of its own, no edge serving two of them.  For
pairs this is `CarriesBoth` (`carriesAll_pair_iff`).

* **Cuts** (`exists_disjoint_walks_iff`).  In a finite set `D` of arcs, let each member `b` of a finite set `s` have a
  set `A b` of starting points.  There are walks to `x`, one for each member from one of its starting points, no two of
  them sharing an arc, iff for each set `U` of vertices without `x`, at most as many members have all their starting
  points in `U` as arcs of `D` leave `U`.  This is Menger's theorem for arcs, with sets of starting points.
* **A matroid** (`exists_matroid_disjoint_walks`).  The sets `s` that have such walks are the independent sets of a
  matroid: sets `U` at which equality holds are closed under union, which gives the exchange.
* **Organizations** (`carriesAll_iff_cuts`, `joint_sets_matroid`).  So a set of bearers reaches a whole at once iff no
  set of blobs without the whole holds more of the bearers entirely than edges leave it, and the sets that do are the
  independent sets of a matroid.
-/

set_option autoImplicit false

namespace Cascade.State.Present.JointSets

open Relation (ReflTransGen)
open Finset
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Modes
open OrganizationModes OrganizationModes.Examples.SharedLoad

/-! ## Walks in a finite set of arcs -/

section Walks
variable {V β : Type*} [DecidableEq V] [DecidableEq β]

/-- The number of arcs of `D` that leave `U`. -/
def leaving (D : Finset (V × V)) (U : Finset V) : ℕ := #{e ∈ D | e.1 ∈ U ∧ e.2 ∉ U}

/-- The number of members of `s` all of whose starting points lie in `U`. -/
def confined (A : β → Finset V) (s : Finset β) (U : Finset V) : ℕ := #{b ∈ s | A b ⊆ U}

/-- Walks to `x` in `D`, one for each member of `s` from one of its starting points, no two sharing an arc. -/
def Linked (D : Finset (V × V)) (A : β → Finset V) (x : V) (s : Finset β) : Prop :=
  ∃ F : β → Finset (V × V), (∀ b ∈ s, F b ⊆ D ∧ ∃ a ∈ A b, ReflTransGen (fun u v => (u, v) ∈ F b) a x) ∧
    ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Disjoint (F b) (F c)

private theorem leaving_union_add_inter (D : Finset (V × V)) (U W : Finset V) :
    leaving D (U ∪ W) + leaving D (U ∩ W) ≤ leaving D U + leaving D W := by
  simp only [leaving, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : e.1 ∈ U <;> by_cases h2 : e.1 ∈ W <;> by_cases h3 : e.2 ∈ U <;> by_cases h4 : e.2 ∈ W <;>
    simp [h1, h2, h3, h4]

omit [DecidableEq β] in
private theorem confined_add (A : β → Finset V) (s : Finset β) (U W : Finset V) :
    confined A s U + confined A s W ≤ confined A s (U ∪ W) + confined A s (U ∩ W) := by
  simp only [confined, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h (h : A b ⊆ U) : A b ⊆ U ∪ W := h.trans subset_union_left
  have h' (h : A b ⊆ W) : A b ⊆ U ∪ W := h.trans subset_union_right
  by_cases h1 : A b ⊆ U <;> by_cases h2 : A b ⊆ W <;> simp [h1, h2, h, h', subset_inter_iff]

private theorem confined_erase (A : β → Finset V) {s : Finset β} {b : β} (hb : b ∈ s) (U : Finset V) :
    confined A s U = confined A (s.erase b) U + if A b ⊆ U then 1 else 0 := by
  simp only [confined, card_filter]
  exact (sum_erase_add _ _ hb).symm

omit [DecidableEq β] in
private theorem confined_mono (A : β → Finset V) (s : Finset β) {U W : Finset V} (h : U ⊆ W) :
    confined A s U ≤ confined A s W :=
  card_le_card (monotone_filter_right _ fun _ _ k => k.trans h)

omit [DecidableEq β] in
private theorem tight_union {D : Finset (V × V)} {A : β → Finset V} {s : Finset β} {U W : Finset V}
    (hU : leaving D U ≤ confined A s U) (hW : leaving D W ≤ confined A s W)
    (hi : confined A s (U ∩ W) ≤ leaving D (U ∩ W)) :
    leaving D (U ∪ W) ≤ confined A s (U ∪ W) := by
  have := leaving_union_add_inter D U W
  have := confined_add A s U W
  omega

private theorem exists_first_arc [Fintype V] {D : Finset (V × V)} {A : β → Finset V} {x : V} {s : Finset β}
    (h : ∀ U, x ∉ U → confined A s U ≤ leaving D U) {b : β} (hb : b ∈ s) (hx : x ∉ A b) :
    ∃ u ∈ A b, ∃ v, (u, v) ∈ D ∧ ∀ U, x ∉ U →
      confined (Function.update A b {v}) s U ≤ leaving (D.erase (u, v)) U := by
  -- the sets at which equality holds and which do not have all starting points of `b` have a greatest one
  let P (U : Finset V) : Prop := x ∉ U ∧ leaving D U ≤ confined A s U ∧ ¬ A b ⊆ U
  have ne : ¬ A b ⊆ ∅ := fun k => by
    have h1 := h ∅ (notMem_empty x)
    rw [confined_erase A hb, ite_eq_left k] at h1
    simp [leaving] at h1
  have union {U W : Finset V} (hU : P U) (hW : P W) : P (U ∪ W) := by
    have hx : x ∉ U ∪ W := by simp [hU.1, hW.1]
    have hx' : x ∉ U ∩ W := fun k => hU.1 (mem_inter.1 k).1
    have h1 := h _ hx
    have h2 := h _ hx'
    have hU' := hU.2.1
    have hW' := hW.2.1
    have hi : ¬ A b ⊆ U ∩ W := fun k => hU.2.2 (k.trans inter_subset_left)
    rw [confined_erase A hb, ite_eq_right hU.2.2, add_zero] at hU'
    rw [confined_erase A hb, ite_eq_right hW.2.2, add_zero] at hW'
    rw [confined_erase A hb, ite_eq_right hi, add_zero] at h2
    have bound := tight_union hU' hW' h2
    rw [confined_erase A hb] at h1
    have miss : ¬ A b ⊆ U ∪ W := fun k => by rw [ite_eq_left k] at h1; omega
    exact ⟨hx, by rwa [confined_erase A hb, ite_eq_right miss, add_zero], miss⟩
  obtain ⟨T, hT, max⟩ : ∃ T, P T ∧ ∀ U, P U → U ⊆ T := by
    classical
    obtain ⟨T, hT, max⟩ := exists_max_image (univ.filter P) card
      ⟨∅, mem_filter.2 ⟨mem_univ _, notMem_empty x, by simp [leaving], ne⟩⟩
    have hT := (mem_filter.1 hT).2
    refine ⟨T, hT, fun U hU => ?_⟩
    have := eq_of_subset_of_card_le subset_union_right (max _ (mem_filter.2 ⟨mem_univ _, union hU hT⟩))
    exact this ▸ subset_union_left
  obtain ⟨u, hu, huT⟩ := not_subset.1 hT.2.2
  obtain ⟨v, hv, hvT⟩ : ∃ v, (u, v) ∈ D ∧ v ∉ insert u T := by
    by_contra! k
    have hx' : x ∉ insert u T := fun h => (mem_insert.1 h).elim (fun e => hx (e ▸ hu)) hT.1
    have h1 := h _ hx'
    have h2 : leaving D (insert u T) ≤ leaving D T := card_le_card fun e he => by
      obtain ⟨he, h1, h2⟩ := mem_filter.1 he
      refine mem_filter.2 ⟨he, (mem_insert.1 h1).resolve_left fun e1 => h2 (k _ (by rwa [← e1])), fun h => h2 ?_⟩
      exact mem_insert_of_mem h
    have h3 := confined_mono A (s.erase b) (subset_insert u T)
    have h4 := hT.2.1
    rw [confined_erase A hb, ite_eq_right hT.2.2] at h4
    by_cases hA : A b ⊆ insert u T
    · rw [confined_erase A hb, ite_eq_left hA] at h1; omega
    · refine huT (max _ ⟨hx', ?_, hA⟩ (mem_insert_self u T))
      rw [confined_erase A hb, ite_eq_right hA]; omega
  refine ⟨u, hu, v, hv, fun U hxU => ?_⟩
  have h1 := h U hxU
  have hP : u ∈ U ∨ v ∈ U → A b ⊆ U ∨ confined A s U < leaving D U := fun k => by
    by_contra! hn
    exact k.elim (fun k => huT (max U ⟨hxU, hn.2, hn.1⟩ k))
      fun k => hvT (mem_insert_of_mem (max U ⟨hxU, hn.2, hn.1⟩ k))
  have e1 : confined (Function.update A b {v}) (s.erase b) U = confined A (s.erase b) U := by
    refine congrArg card (filter_congr fun c hc => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hc)]
  have e2 : leaving D U = leaving (D.erase (u, v)) U + if u ∈ U ∧ v ∉ U then 1 else 0 := by
    simp only [leaving, card_filter]
    exact (sum_erase_add _ _ hv).symm
  rw [confined_erase _ hb, e1, Function.update_self]
  rw [confined_erase A hb] at h1 hP
  rw [e2] at h1 hP
  simp only [singleton_subset_iff]
  by_cases k1 : u ∈ U <;> by_cases k2 : v ∈ U <;> by_cases k3 : A b ⊆ U <;> simp [k1, k2, k3] at h1 hP ⊢ <;> omega

theorem exists_disjoint_walks_iff [Fintype V] {D : Finset (V × V)} {A : β → Finset V} {x : V} {s : Finset β} :
    Linked D A x s ↔ ∀ U, x ∉ U → confined A s U ≤ leaving D U := by
  constructor
  · rintro ⟨F, hF, hd⟩ U hx
    have ex : ∀ b ∈ s.filter (A · ⊆ U), ∃ e ∈ F b, e.1 ∈ U ∧ e.2 ∉ U := fun b hb => by
      obtain ⟨hb, hU⟩ := mem_filter.1 hb
      obtain ⟨-, a, ha, r⟩ := hF b hb
      by_contra! k
      have all : ∀ y, ReflTransGen (fun u v => (u, v) ∈ F b) a y → y ∈ U := fun y r => by
        induction r with
        | refl => exact hU ha
        | tail _ e ih => exact k _ e ih
      exact hx (all x r)
    have : Nonempty (V × V) := ⟨(x, x)⟩
    choose! f hf using ex
    refine card_le_card_of_injOn f (fun b hb => ?_) fun b hb c hc e => ?_
    · exact mem_filter.2 ⟨(hF b (mem_filter.1 hb).1).1 (hf b hb).1, (hf b hb).2⟩
    · by_contra hne
      exact disjoint_left.1 (hd b (mem_filter.1 hb).1 c (mem_filter.1 hc).1 hne) (hf b hb).1 (e ▸ (hf c hc).1)
  · intro h
    induction D using Finset.strongInduction generalizing A with
    | H D ih =>
      by_cases hs : ∀ b ∈ s, x ∈ A b
      · exact ⟨fun _ => ∅, fun b hb => ⟨empty_subset _, x, hs b hb, .refl⟩, fun _ _ _ _ _ => disjoint_empty_left _⟩
      push Not at hs
      obtain ⟨b, hb, hx⟩ := hs
      obtain ⟨u, hu, v, hv, h'⟩ := exists_first_arc h hb hx
      obtain ⟨F, hF, hd⟩ := ih _ (erase_ssubset hv) h'
      have new {c : β} (hc : c ∈ s) : (u, v) ∉ F c := fun k => notMem_erase _ _ ((hF c hc).1 k)
      refine ⟨Function.update F b (insert (u, v) (F b)), fun c hc => ?_, fun c hc d hd' hne => ?_⟩
      · by_cases e : c = b
        · subst e
          obtain ⟨h1, a, ha, r⟩ := hF c hc
          rw [Function.update_self, mem_singleton] at ha
          subst ha
          rw [Function.update_self]
          exact ⟨insert_subset hv (h1.trans (erase_subset _ _)), u, hu,
            .head (mem_insert_self _ _) (ReflTransGen.mono (fun _ _ k => mem_insert_of_mem k) _ _ r)⟩
        · have := hF c hc
          rw [Function.update_of_ne e] at this ⊢
          exact ⟨this.1.trans (erase_subset _ _), this.2⟩
      · by_cases e : c = b
        · subst e
          rw [Function.update_self, Function.update_of_ne hne.symm, disjoint_insert_left]
          exact ⟨new hd', hd c hc d hd' hne⟩
        · rw [Function.update_of_ne e]
          by_cases e' : d = b
          · subst e'
            rw [Function.update_self, disjoint_insert_right]
            exact ⟨new hc, hd c hc d hd' hne⟩
          · rw [Function.update_of_ne e']
            exact hd c hc d hd' hne

private theorem linked_augment [Fintype V] {D : Finset (V × V)} {A : β → Finset V} {x : V} {s t : Finset β}
    (hs : Linked D A x s) (ht : Linked D A x t) (hc : #s < #t) : ∃ b ∈ t, b ∉ s ∧ Linked D A x (insert b s) := by
  rw [exists_disjoint_walks_iff] at hs ht
  by_contra! k
  have tight : ∀ b ∈ t \ s, ∃ U, x ∉ U ∧ leaving D U ≤ confined A s U ∧ A b ⊆ U := fun b hb => by
    obtain ⟨hb, hbs⟩ := mem_sdiff.1 hb
    have := k b hb hbs
    rw [exists_disjoint_walks_iff] at this
    push Not at this
    obtain ⟨U, hx, h⟩ := this
    have h1 := hs U hx
    rw [confined_erase A (mem_insert_self b s), erase_insert hbs] at h
    by_cases hA : A b ⊆ U
    · rw [ite_eq_left hA] at h; exact ⟨U, hx, by omega, hA⟩
    · rw [ite_eq_right hA] at h; omega
  have all : ∀ r ⊆ t \ s, ∃ U, x ∉ U ∧ leaving D U ≤ confined A s U ∧ ∀ b ∈ r, A b ⊆ U := fun r => by
    induction r using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, notMem_empty x, by simp [leaving], by simp⟩
    | insert b r _ ih =>
      intro hr
      obtain ⟨U, hU, h1, h2⟩ := ih ((subset_insert _ _).trans hr)
      obtain ⟨W, hW, h3, h4⟩ := tight b (hr (mem_insert_self _ _))
      refine ⟨U ∪ W, by simp [hU, hW], ?_, fun c hc => ?_⟩
      · exact tight_union h1 h3 (hs _ fun k => hU (mem_inter.1 k).1)
      · rcases mem_insert.1 hc with rfl | hc
        exacts [h4.trans subset_union_right, (h2 c hc).trans subset_union_left]
  obtain ⟨U, hx, h1, h2⟩ := all _ subset_rfl
  have h3 := ht U hx
  have h4 : #{b ∈ t | ¬ A b ⊆ U} ≤ #{b ∈ s | ¬ A b ⊆ U} := card_le_card fun b hb => by
    obtain ⟨hb, hA⟩ := mem_filter.1 hb
    exact mem_filter.2 ⟨by_contra fun hbs => hA (h2 b (mem_sdiff.2 ⟨hb, hbs⟩)), hA⟩
  have h5 := card_filter_add_card_filter_not (s := s) (A · ⊆ U)
  have h6 := card_filter_add_card_filter_not (s := t) (A · ⊆ U)
  simp only [confined] at h1 h3
  omega

theorem exists_matroid_disjoint_walks [Fintype V] (D : Finset (V × V)) (A : β → Finset V) (x : V) :
    ∃ M : Matroid β, ∀ s : Finset β, M.Indep s ↔ Linked D A x s := by
  have h0 : Linked D A x (∅ : Finset β) := ⟨fun _ => ∅, by simp, by simp⟩
  have h1 : ∀ ⦃s t : Finset β⦄, Linked D A x t → s ⊆ t → Linked D A x s := fun _ _ ⟨F, h, h'⟩ hs =>
    ⟨F, fun b hb => h b (hs hb), fun b hb c hc => h' b (hs hb) c (hs hc)⟩
  exact ⟨(IndepMatroid.ofFinset Set.univ _ h0 h1 (fun _ _ => linked_augment) fun _ _ => Set.subset_univ _).matroid,
    fun _ => IndepMatroid.ofFinset_indep _ _ h0 h1 (fun _ _ => linked_augment) fun _ _ => Set.subset_univ _⟩

end Walks

/-! ## Sets of bearers of an organization -/

/-- The bearers of `s` reach the whole `X` at once, each on edges of its own. -/
def CarriesAll (O : Org) (s : Finset ℕ) (X : ℕ) : Prop :=
  ∃ E : ℕ → List (Fin O.n × Fin O.n), (∀ b ∈ s, E b ⊆ O.H.edge ∧ ∃ ℓ, (inMode O (E b)).atoms.reaches b X ℓ) ∧
    ∀ b ∈ s, ∀ c ∈ s, b ≠ c → ∀ e ∈ E b, e ∉ E c

open Classical in
/-- The blobs that have the bearer as a constituent. -/
noncomputable def holders (O : Org) (b : ℕ) : Finset (Fin O.n) := {a | ConstituentOf O.H O.μ a b}

private theorem carriesAll_iff_linked {O : Org} {s : Finset ℕ} {X : ℕ} (hX : X < O.n) :
    CarriesAll O s X ↔ Linked O.H.edge.toFinset (holders O) ⟨X, hX⟩ s := by
  constructor
  · rintro ⟨E, h, hd⟩
    refine ⟨fun b => (E b).toFinset, fun b hb => ⟨fun e he => ?_, ?_⟩, fun b hb c hc hne => ?_⟩
    · exact List.mem_toFinset.2 ((h b hb).1 (List.mem_toFinset.1 he))
    · obtain ⟨a, ha, r⟩ := (JointReach.reaches_iff hX).1 (h b hb).2
      exact ⟨a, by simpa [holders] using ha, by simpa only [List.mem_toFinset] using r⟩
    · exact disjoint_left.2 fun e he he' => hd b hb c hc hne e (List.mem_toFinset.1 he) (List.mem_toFinset.1 he')
  · rintro ⟨F, h, hd⟩
    refine ⟨fun b => (F b).toList, fun b hb => ⟨fun e he => ?_, ?_⟩, fun b hb c hc hne e he he' => ?_⟩
    · exact List.mem_toFinset.1 ((h b hb).1 (mem_toList.1 he))
    · obtain ⟨-, a, ha, r⟩ := h b hb
      exact (JointReach.reaches_iff hX).2 ⟨a, by simpa [holders] using ha, by simpa only [mem_toList] using r⟩
    · exact disjoint_left.1 (hd b hb c hc hne) (mem_toList.1 he) (mem_toList.1 he')

theorem carriesAll_pair_iff {O : Org} {b c X : ℕ} (hne : b ≠ c) :
    CarriesAll O {b, c} X ↔ ∃ ℓ, CarriesBoth O O.H.edge b c X ℓ := by
  constructor
  · rintro ⟨E, h, hd⟩
    obtain ⟨h1, ℓ, r1⟩ := h b (by simp)
    obtain ⟨h2, ℓ', r2⟩ := h c (by simp)
    exact ⟨max ℓ ℓ', JointReach.carriesBoth_max (O := O) (E := O.H.edge) (E₁ := E b) (E₂ := E c)
      h1 h2 (hd b (by simp) c (by simp) hne) r1 r2⟩
  · rintro ⟨ℓ, E₁, E₂, h1, h2, hd, r1, r2⟩
    refine ⟨fun d => if d = b then E₁ else E₂, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true, hne.symm, ite_false]
      exact ⟨⟨h1, ℓ, r1⟩, h2, ℓ, r2⟩
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true, hne.symm, ite_false]
      exact ⟨⟨fun k => absurd rfl k, fun _ => hd⟩, fun _ e k k' => hd e k' k, fun k => absurd rfl k⟩

theorem carriesAll_iff_cuts {O : Org} {s : Finset ℕ} {X : ℕ} (hX : X < O.n) : CarriesAll O s X ↔
    ∀ U : Finset (Fin O.n), ⟨X, hX⟩ ∉ U → #{b ∈ s | holders O b ⊆ U} ≤ #{e ∈ O.H.edge.toFinset | e.1 ∈ U ∧ e.2 ∉ U} :=
  (carriesAll_iff_linked hX).trans exists_disjoint_walks_iff

theorem joint_sets_matroid (O : Org) (X : ℕ) :
    ∃ M : Matroid ℕ, ∀ s : Finset ℕ, M.Indep s ↔ CarriesAll O s X := by
  by_cases hX : X < O.n
  · obtain ⟨M, hM⟩ := exists_matroid_disjoint_walks O.H.edge.toFinset (holders O) ⟨X, hX⟩
    exact ⟨M, fun s => (hM s).trans (carriesAll_iff_linked hX).symm⟩
  · refine ⟨Matroid.loopyOn Set.univ, fun s => ?_⟩
    rw [Matroid.loopyOn_indep_iff, coe_eq_empty]
    refine ⟨fun h => h ▸ ⟨fun _ => [], by simp, by simp⟩, fun ⟨E, h, _⟩ => eq_empty_of_forall_notMem fun b hb => ?_⟩
    exact hX ((h b hb).2.elim fun _ k => k.1)

end Cascade.State.Present.JointSets

-- Recovery checks only

/-! Recovery tests for JointMax.diff. Keep the old argument order, including the named witness w. -/

set_option autoImplicit false

namespace Cascade.State.Present.Recover

open Relation (ReflTransGen)
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Modes
open Cascade.State.Present.OrganizationModes.Examples.SharedLoad
open Cascade.State.Present.JointSets (CarriesAll)

theorem exists_carriesBoth_iff {O : Org} (w : O.wellFormed = true) {E : List (Fin O.n × Fin O.n)} {b b' X : ℕ}
    (hX : X < O.n) : (∃ ℓ, CarriesBoth O E b b' X ℓ) ↔
      ∃ a a', ConstituentOf O.H O.μ a b ∧ ConstituentOf O.H O.μ a' b' ∧ ∃ F G : Fin O.n → Fin O.n → Prop,
        (∀ u v, F u v → (u, v) ∈ E) ∧ (∀ u v, G u v → (u, v) ∈ E) ∧ (∀ u v, F u v → ¬ G u v) ∧
          ReflTransGen F a ⟨X, hX⟩ ∧ ReflTransGen G a' ⟨X, hX⟩ := by
  clear w
  exact JointReach.exists_carriesBoth_iff (O := O) (E := E) (b := b) (b' := b') (X := X) hX

theorem carriesBoth_exchange {O : Org} (w : O.wellFormed = true) {E : List (Fin O.n × Fin O.n)} {b c d X : ℕ}
    (h : ∃ ℓ, CarriesBoth O E b d X ℓ) (hc : ∃ ℓ, (inMode O E).atoms.reaches c X ℓ) :
    (∃ ℓ, CarriesBoth O E c d X ℓ) ∨ ∃ ℓ, CarriesBoth O E c b X ℓ := by
  clear w
  exact JointReach.carriesBoth_exchange (O := O) (E := E) (b := b) (c := c) (d := d) (X := X) h hc

theorem carriesAll_pair_iff {O : Org} (w : O.wellFormed = true) {b c X : ℕ} (hne : b ≠ c) :
    CarriesAll O {b, c} X ↔ ∃ ℓ, CarriesBoth O O.H.edge b c X ℓ := by
  clear w
  exact JointSets.carriesAll_pair_iff (O := O) (b := b) (c := c) (X := X) hne

-- On the diagonal {0, 0} is the singleton. Every reaching mode must use (1, 2).
theorem fan_one_diagonal :
    (fan 1).wellFormed = true ∧ CarriesAll (fan 1) {0} 0 ∧
      ¬ ∃ ℓ, CarriesBoth (fan 1) (fan 1).H.edge 0 0 0 ℓ := by
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨fun _ => (fan 1).H.edge, ?_, ?_⟩
    · intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      have sub := List.Subset.refl (fan 1).H.edge
      refine ⟨sub, 2, (fan_reaches (n := 1) sub 0 2).2 ?_⟩
      exact ⟨by decide, le_rfl, 2, by decide, by decide⟩
    · intro b hb c hc hne
      exact (hne ((Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hc).symm)).elim
  · rintro ⟨ℓ, E₁, E₂, h₁, h₂, hd, r₁, r₂⟩
    have forced {E : List (Fin 3 × Fin 3)} (sub : E ⊆ (fan 1).H.edge)
        (hr : (inMode (fan 1) E).atoms.reaches 0 0 ℓ) : (1, 2) ∈ E := by
      obtain ⟨_, _, m, hm, _⟩ := (fan_reaches (n := 1) sub 0 ℓ).1 hr
      have only : ∀ v : Fin 3, ((1 : Fin 3), v) ∈ (fan 1).H.edge → v = 2 := by decide
      obtain rfl := only m (sub hm)
      exact hm
    exact hd (1, 2) (forced h₁ r₁) (forced h₂ r₂)

end Cascade.State.Present.Recover
