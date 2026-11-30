module
/-
Adapted from TauCeti.MeasureTheory.Integral.CircleLIntegral,
exists_circleLIntegral_lt_of_lintegral_sq_ne_top (Tau Ceti contributors,
Apache-2.0): retain the same proved annular Wolff estimate, choose the OUTER
radius large instead of the inner radius small. No sibling source modified.
-/
public import TauCeti.MeasureTheory.Integral.CircleLIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ENNReal
namespace MCWDClassification

/-- The already proved arbitrary-weight annular length--area estimate also
selects arbitrarily LARGE circles of arbitrarily small length when total
square area is finite. This is Noshiro's logarithmic-divergence step in the
same original circleL normalization. -/
theorem exists_large_circleLIntegral_lt_of_lintegral_sq_ne_top
    {g : ℂ → ENNReal} (hg : Measurable g) (ζ : ℂ)
    (hfin : (∫⁻ z, g z ^ 2) ≠ ⊤) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ ρ : ℝ, M < ρ ∧ 0 < ρ ∧ TauCeti.circleLIntegral g ζ ρ < ENNReal.ofReal c := by
  have hAtop : ENNReal.ofReal (2*Real.pi) * ∫⁻ z, g z ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  let A : ℝ := (ENNReal.ofReal (2*Real.pi) * ∫⁻ z, g z ^ 2).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  let L : ℝ := (A+1)/c^2
  have hL : 0 < L := div_pos (by linarith) (sq_pos_of_pos hc)
  have hcL : c^2 * L = A+1 := by dsimp [L]; field_simp
  let r : ℝ := max M 1
  have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  let R : ℝ := r * exp L
  have hrR : r < R := by
    dsimp [R]
    exact lt_mul_of_one_lt_right hr (one_lt_exp_iff.mpr hL)
  have hlog : log (R/r) = L := by
    have heq : R/r = exp L := by dsimp [R]; field_simp
    rw [heq,log_exp]
  have hthreshold : ENNReal.ofReal (2*Real.pi) * ∫⁻ z, g z ^ 2 <
      ENNReal.ofReal c ^ 2 * ENNReal.ofReal (log (R/r)) := by
    have hAeq : ENNReal.ofReal (2*Real.pi) * ∫⁻ z, g z ^ 2 = ENNReal.ofReal A :=
      (ENNReal.ofReal_toReal hAtop).symm
    rw [hAeq,hlog,←ENNReal.ofReal_pow hc.le,
      ←ENNReal.ofReal_mul (sq_nonneg c),hcL]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨ρ,hρ,hsmall⟩ := TauCeti.exists_circleLIntegral_sq_lt hg ζ hr hrR hthreshold
  refine ⟨ρ,lt_of_le_of_lt (le_max_left _ _) hρ.1,hr.trans hρ.1,?_⟩
  by_contra hnot
  exact (not_le.mpr hsmall) (pow_le_pow_left' (not_lt.mp hnot) 2)

end MCWDClassification
