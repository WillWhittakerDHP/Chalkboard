import Mathlib

/-!
Q2 — Holds as a qualitative consequence, not a literal transcription. CascadeMemory/Settling/Parity/RandomSupply.lean:198 is a Wanted. I opened arXiv:1608.03314v5 (3 Feb 2017), pp. 2–4. Relabelling [n] by a finite type preserves the biased product law. Upper closure and transitivity of the family’s automorphism group agree exactly. No intersection assumption belongs to Prop. 2.3.

The paper prints all n, a universal positive constant, 0<p,ε<1 and μp>ε implying μr>1−ε at the specified capped shift r. Cascade takes ε>0 with no upper bound, adds δ>0 and a uniform eventual cutoff m(ε,δ), allows arbitrary p,q in [0,1] without ordering, and bounds q−p≤δ given μp≥ε and μq≤1−ε. The weak upper test negates the strict conclusion at q. The weak lower test includes equality. The cap is no longer a condition on q.

If q−p>δ then p<1. At p=0 positive mass forces the empty set into the family, hence fullness, impossible. Take η=min(ε/2,1/4). For all sufficiently large n≥2 the printed shift at η is ≤δ, so r≤p+δ<q≤1. Apply the proposition at p,η and use monotonicity to get μq≥μr>1−η>1−ε. This covers q=1 and avoids relying on the printed formula at n=1 or ε>1/2. No substantive hypothesis is missing. The qualitative bound alone supplies no stated rate.
-/

namespace A014

/-- Conditional comparison for one family. The source is needed only at a smaller
tolerance, with its prescribed displacement already bounded by δ. -/
theorem width_of_shift (μ : ℝ → ℝ) (mono : MonotoneOn μ (Set.Icc 0 1))
    (zero : 0 < μ 0 → ∀ x ∈ Set.Icc (0 : ℝ) 1, μ x = 1)
    {ε δ p q : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (lo : ε ≤ μ p) (hi : μ q ≤ 1 - ε)
    (shift : ∀ η : ℝ, η = min (ε/2) (1/4) → 0 < η → η < 1/2 →
      ∀ x : ℝ, 0 < x → x < 1 → η < μ x →
        ∃ s : ℝ, 0 ≤ s ∧ s ≤ δ ∧ 1 - η < μ (min 1 (x+s))) :
    q - p ≤ δ := by
  by_contra! gap
  have hp' : 0 < p := by
    rcases hp.1.eq_or_lt with h | h
    · subst p
      rw [zero (he.trans_le lo) q hq] at hi
      linarith
    exact h
  let η := min (ε/2) (1/4)
  have small : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have half : η < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨s, hs, hs', jump⟩ := shift η rfl (by unfold η; positivity) half p hp'
    (by linarith [hq.2]) (small.trans_le lo)
  have h : p+s ≤ q := by linarith
  rw [min_eq_right (h.trans hq.2)] at jump
  exact (not_lt_of_ge ((mono ⟨by linarith, h.trans hq.2⟩ hq h).trans hi))
    (lt_trans (by linarith : 1-ε < 1-η) jump)

end A014
