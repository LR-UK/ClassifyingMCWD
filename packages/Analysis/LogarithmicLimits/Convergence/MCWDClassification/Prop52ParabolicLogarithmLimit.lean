module
public import MCWDClassification.Prop52ReflectedStripCoordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section
open Set Function Filter Topology Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The Mathlib logarithm remainder estimate, in the precise scaled form
needed when two strip endpoints coalesce in the parabolic limit branch. -/
theorem prop52_scaled_log_error_bound (ε : ℝ) (hε : 0 < ε) (z : ℂ)
    (hz : ‖(ε : ℂ) * z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + (ε : ℂ) * z) / (ε : ℂ) - z‖ ≤ ε * ‖z‖ ^ 2 := by
  have hz1 : ‖(ε : ℂ) * z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hhalf : (1 : ℝ) / 2 ≤ 1 - ‖(ε : ℂ) * z‖ := by linarith
  have hinv : (1 - ‖(ε : ℂ) * z‖)⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    norm_num at h
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using h
  have hT := Complex.norm_log_one_add_sub_self_le hz1
  have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖(ε : ℂ) * z‖)
  have herror : ‖Complex.log (1 + (ε : ℂ) * z) - (ε : ℂ) * z‖ ≤ ‖(ε : ℂ) * z‖ ^ 2 := by
    nlinarith
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hid : Complex.log (1 + (ε : ℂ) * z) / (ε : ℂ) - z =
      (Complex.log (1 + (ε : ℂ) * z) - (ε : ℂ) * z) / (ε : ℂ) := by
    field_simp [hεC]
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  apply (div_le_iff₀ hε).mpr
  calc
    ‖Complex.log (1 + (ε : ℂ) * z) - (ε : ℂ) * z‖ ≤ (ε * ‖z‖) ^ 2 := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] using herror
    _ = ε * ‖z‖ ^ 2 * ε := by ring

/-- First-order logarithmic coordinates converge uniformly on bounded
sets as the positive scale tends to0. This is the actual analytic input
for the strip-to-half-plane comparison, not a coordinate-convergence hypothesis. -/
theorem prop52_scaled_log_tendstoUniformlyOn_closedBall
    (ε : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < ε n)
    (ht : Tendsto ε atTop (𝓝 0)) (R : ℝ) (hR : 0 < R) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => Complex.log (1 + (ε n : ℂ) * z) / (ε n : ℂ))
      id atTop (closedBall (0 : ℂ) R) := by
  have hs : Tendsto (fun n => ε n * R) atTop (𝓝 0) := by simpa using ht.mul_const R
  have he : Tendsto (fun n => ε n * R ^ 2) atTop (𝓝 0) := by simpa using ht.mul_const (R ^ 2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hpos, hs.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    he.eventually (isOpen_Iio.mem_nhds hδ)] with n hn hns hne
  intro z hz
  have hzn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hhalf : ‖(ε n : ℂ) * z‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    nlinarith
  rw [dist_eq_norm, norm_sub_rev]
  have hzsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
  exact lt_of_le_of_lt ((prop52_scaled_log_error_bound (ε n) hn z hhalf).trans
    (mul_le_mul_of_nonneg_left hzsq hn.le)) hne

end MCWDClassification
