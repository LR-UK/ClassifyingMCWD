module
public import MCWDClassification.Section5BoundedFatou

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The standard positive-real-part boundary peak used to estimate the mass
of a single boundary value: it equals one at ξ and tends to zero in the disc
as r tends to one. Its real part is nonnegative on the closed unit disc. -/
def discBoundaryPeak (r : ℝ) (ξ z : ℂ) : ℂ :=
  ((1 - r : ℝ) : ℂ) / (1 - (r : ℂ) * conj ξ * z)

theorem boundaryPeak_denominator_lower {r : ℝ} {ξ z : ℂ}
    (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) (hz : ‖z‖ ≤ 1) :
    1 - r ≤ ‖1 - (r : ℂ) * conj ξ * z‖ := by
  have hm : ‖(r : ℂ) * conj ξ * z‖ ≤ r := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, Complex.norm_conj, hξ, mul_one]
    exact mul_le_of_le_one_right hr hz
  have ht := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * conj ξ * z)
  simp only [norm_one] at ht
  linarith

theorem boundaryPeak_denominator_ne_zero {r : ℝ} {ξ z : ℂ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hξ : ‖ξ‖ = 1) (hz : ‖z‖ ≤ 1) :
    1 - (r : ℂ) * conj ξ * z ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hr1).trans_le (boundaryPeak_denominator_lower hr hξ hz))

theorem norm_discBoundaryPeak_le_one {r : ℝ} {ξ z : ℂ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hξ : ‖ξ‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖discBoundaryPeak r ξ z‖ ≤ 1 := by
  rw [discBoundaryPeak, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hr1.le)]
  have hd := boundaryPeak_denominator_lower hr hξ hz
  exact (div_le_one ((sub_pos.mpr hr1).trans_le hd)).mpr hd

theorem discBoundaryPeak_re_nonneg {r : ℝ} {ξ z : ℂ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hξ : ‖ξ‖ = 1) (hz : ‖z‖ ≤ 1) :
    0 ≤ (discBoundaryPeak r ξ z).re := by
  have hm : ‖(r : ℂ) * conj ξ * z‖ ≤ r := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, Complex.norm_conj, hξ, mul_one]
    exact mul_le_of_le_one_right hr hz
  have hd : 0 ≤ (1 - (r : ℂ) * conj ξ * z).re := by
    simp only [Complex.sub_re, Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (hm.trans hr1.le))
  rw [discBoundaryPeak, Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr1.le) hd) (Complex.normSq_nonneg _)

theorem discBoundaryPeak_at_boundary {r : ℝ} {ξ : ℂ}
    (hr1 : r < 1) (hξ : ‖ξ‖ = 1) : discBoundaryPeak r ξ ξ = 1 := by
  have hm : conj ξ * ξ = 1 := by
    rw [mul_comm, Complex.mul_conj', hξ]
    norm_num
  have hn : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hr1))
  simp only [discBoundaryPeak, mul_assoc, hm, mul_one]
  rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl]
  exact div_self hn

theorem discBoundaryPeak_at_zero (r : ℝ) (ξ : ℂ) :
    discBoundaryPeak r ξ 0 = ((1 - r : ℝ) : ℂ) := by
  simp [discBoundaryPeak]

theorem analyticAt_discBoundaryPeak {r : ℝ} {ξ z : ℂ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hξ : ‖ξ‖ = 1) (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (discBoundaryPeak r ξ) z := by
  have heq : discBoundaryPeak r ξ =
      (fun w => ((1 - r : ℝ) : ℂ) / (1 - (r : ℂ) * conj ξ * w)) := rfl
  rw [heq]
  exact analyticAt_const.div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (boundaryPeak_denominator_ne_zero hr hr1 hξ hz)

end MCWDClassification
