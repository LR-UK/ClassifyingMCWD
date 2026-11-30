module
public import MCWDClassification.PreferredLimitDerivatives

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The normalised Schwarz equality case used at lines 660--663:
a pointed disc map with derivative of norm one and nonnegative real
derivative is the identity. -/
theorem pointed_planeMap_eq_id_of_normalized_derivative
    (G : ℂ → ℂ) (hhol : DifferentiableOn ℂ G (ball (0 : ℂ) 1))
    (hmap : MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hzero : G 0 = 0)
    (him : (deriv G 0).im = 0) (hre : 0 ≤ (deriv G 0).re)
    (hnorm : ‖deriv G 0‖ = 1) : EqOn G id (ball (0 : ℂ) 1) := by
  have hdreal : deriv G 0 = ((deriv G 0).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him
  have hreone : (deriv G 0).re = 1 := by
    rw [hdreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre] at hnorm
    exact hnorm
  have hd : deriv G 0 = 1 := by rw [hdreal, hreone]; rfl
  have hm : MapsTo G (ball (0 : ℂ) 1) (closedBall (G 0) 1) := by
    rw [hzero]
    exact fun z hz => ball_subset_closedBall (hmap hz)
  have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hhol hm
    (mem_ball_self (by norm_num : (0 : ℝ) < 1))
    (show ‖dslope G 0 0‖ = (1 : ℝ) / 1 by simpa only [dslope_same, div_one] using hnorm)
  intro z hz
  simpa only [hzero, sub_zero, dslope_same, hd, smul_eq_mul, one_mul, mul_one, zero_add, id_eq]
    using he hz

/-- For limits of preferred iterates the derivative normalisation is
proved, so the only additional equality-case input is the derivative norm. -/
theorem PreferredDiscLift.limit_eq_id_of_derivative_norm_one
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (j : ℕ) (k : ℕ → ℕ) (G : ℂ → ℂ)
    (hlim : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map j (k n) u : ℂ)))
      G atTop (ball (0 : ℂ) 1))
    (hhol : DifferentiableOn ℂ G (ball (0 : ℂ) 1))
    (hmap : MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hzero : G 0 = 0)
    (hnorm : ‖deriv G 0‖ = 1) : EqOn G id (ball (0 : ℂ) 1) := by
  obtain ⟨him, hre⟩ := L.lifted_iterate_limit_derivative_nonnegative j k G hlim
  exact pointed_planeMap_eq_id_of_normalized_derivative G hhol hmap hzero him hre hnorm

end MCWDClassification

