import B2Group
set_option autoImplicit false

/-! # Groups of starting points, with tests that change what they test
The strategies of `B2Group` leave situations alone.  Here a group of *starts* is broken up when two of its members give
different reports, whatever has become of them.  `g` says where each start has got to. -/
namespace Rival
variable {X S E Y : Type*}

def Short : Plan E Y Unit → ℕ → Prop
  | .ret _, _ => True
  | .ask _ _, 0 => False
  | .ask _ k, n + 1 => ∀ y, Short (k y) n

/-- Within `n` readings every group in demand among the starts `Γ` can be broken up. -/
def FromStart (M : Sys S E Y) (D : Set (Set X)) (g : X → S) (n : ℕ) (Γ : Set X) : Prop :=
  ∃ p : Plan E Y Unit, Short p n ∧ ∀ K ⊆ Γ, K ∈ D → ∃ x ∈ K, ∃ y ∈ K, M.log p (g x) ≠ M.log p (g y)

theorem fromStart_zero {M : Sys S E Y} {D : Set (Set X)} {g : X → S} {Γ : Set X} :
    FromStart M D g 0 Γ ↔ Met D Γ := by
  constructor
  · rintro ⟨_ | ⟨e, k⟩, h, s⟩ K hK d
    · obtain ⟨x, _, y, _, n⟩ := s K hK d; exact n rfl
    · exact h
  · exact fun h => ⟨.ret (), trivial, fun K hK d => (h K hK d).elim⟩

/-- One reading at a time: the live starts shrink, and each has moved. -/
theorem fromStart_succ {M : Sys S E Y} {D : Set (Set X)} (h0 : ∅ ∉ D) {g : X → S} {n : ℕ} {Γ : Set X} :
    FromStart M D g (n + 1) Γ ↔
      Met D Γ ∨ ∃ e, ∀ r, FromStart M D (fun x => M.act e (g x)) n {x | x ∈ Γ ∧ M.read e (g x) = r} := by
  constructor
  · rintro ⟨_ | ⟨e, k⟩, h, s⟩
    · exact .inl fun K hK d => by obtain ⟨x, _, y, _, n⟩ := s K hK d; exact n rfl
    · refine .inr ⟨e, fun r => ⟨k r, h r, fun K hK d => ?_⟩⟩
      obtain ⟨x, hx, y, hy, n⟩ := s K (fun x hx => (hK hx).1) d
      refine ⟨x, hx, y, hy, fun l => n ?_⟩
      simp only [Sys.log, (hK hx).2, (hK hy).2, l]
  · rintro (h | ⟨e, h⟩)
    · exact ⟨.ret (), trivial, fun K hK d => (h K hK d).elim⟩
    · choose k hk hs using h
      refine ⟨.ask e k, hk, fun K hK d => ?_⟩
      obtain ⟨z, hz⟩ : K.Nonempty := Set.nonempty_iff_ne_empty.2 fun c => h0 (c ▸ d)
      by_cases c : ∀ x ∈ K, M.read e (g x) = M.read e (g z)
      · obtain ⟨x, hx, y, hy, n⟩ := hs _ K (fun x hx => ⟨hK hx, c x hx⟩) d
        refine ⟨x, hx, y, hy, fun l => n ?_⟩
        simp only [Sys.log, List.cons.injEq, c x hx, c y hy, true_and] at l; exact l
      · push Not at c
        obtain ⟨x, hx, n⟩ := c
        exact ⟨x, hx, z, hz, fun l => n (List.cons.inj l).1⟩

#print axioms fromStart_succ
end Rival
