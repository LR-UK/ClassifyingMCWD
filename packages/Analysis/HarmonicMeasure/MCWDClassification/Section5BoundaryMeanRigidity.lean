module
public import MCWDClassification.Section5ComplexFatouBoundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory
open scoped Topology Real
noncomputable section
namespace MCWDClassification

/-- A bounded disc function has no radial limit with norm exceeding its bound. -/
theorem norm_radial_limit_le {f : ℂ → ℂ} {M : ℝ}
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) {θ : ℝ} {w : ℂ}
    (hw : Tendsto (fun r : ℝ => f (r * circleMap 0 1 θ)) (𝓝[<] 1) (𝓝 w)) :
    ‖w‖ ≤ M := by
  apply le_of_tendsto hw.norm
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
  apply hbound
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr.1, norm_circleMap_zero, abs_one, mul_one]
  exact hr.2

/-- An integrable, periodic, nonnegative boundary deficit with zero mean
vanishes almost everywhere. The real-angle conclusion covers all periods. -/
theorem ae_angle_norm_eq_one_of_mean {ψ : ℂ → ℂ}
    (hψ : CircleIntegrable (fun ζ => ‖ψ ζ‖) 0 1)
    (hle : ∀ᵐ θ : ℝ, ‖ψ (circleMap 0 1 θ)‖ ≤ 1)
    (hmean : Real.circleAverage (fun ζ => ‖ψ ζ‖) 0 1 = 1) :
    ∀ᵐ θ : ℝ, ‖ψ (circleMap 0 1 θ)‖ = 1 := by
  let v : ℝ → ℝ := fun θ => 1 - ‖ψ (circleMap 0 1 θ)‖
  have hv : IntervalIntegrable v volume 0 (2 * π) :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * π)).sub hψ
  have hvp : Periodic v (2 * π) := (periodic_circleMap 0 1).comp (fun ζ => 1 - ‖ψ ζ‖)
  have hzero : ∫ θ in (0 : ℝ)..2 * π, v θ = 0 := by
    have hm : Real.circleAverage (fun ζ => 1 - ‖ψ ζ‖) 0 1 = 0 := by
      rw [Real.circleAverage_fun_sub (circleIntegrable_const 1 0 1) hψ,
        Real.circleAverage_const, hmean, sub_self]
    change (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, v θ) = 0 at hm
    exact (mul_eq_zero.mp hm).resolve_left (inv_ne_zero (ne_of_gt Real.two_pi_pos))
  have hnonneg : ∀ᵐ θ : ℝ, 0 ≤ v θ := hle.mono (fun θ hθ => sub_nonneg.mpr hθ)
  have hall : ∀ n : ℤ,
      v =ᵐ[volume.restrict (Ioc (n • (2 * π)) ((n + 1) • (2 * π)))] 0 := by
    intro n
    have hab : n • (2 * π) ≤ (n + 1) • (2 * π) := by
      simp only [add_zsmul, one_zsmul]
      linarith [Real.two_pi_pos]
    apply (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab
      (ae_restrict_of_ae hnonneg) (hvp.intervalIntegrable₀ (ne_of_gt Real.two_pi_pos) hv _ _)).mp
    simpa only [add_zsmul, one_zsmul, zero_add] using
      (hvp.intervalIntegral_add_eq (n • (2 * π)) 0).trans (by simpa only [zero_add] using hzero)
  have heq : v =ᵐ[volume] 0 := by
    rw [← Measure.restrict_univ (μ := volume),
      ← iUnion_Ioc_zsmul Real.two_pi_pos]
    exact (ae_restrict_iUnion_iff _ _).mpr hall
  filter_upwards [heq] with θ hθ
  dsimp [v] at hθ
  linarith

end MCWDClassification
