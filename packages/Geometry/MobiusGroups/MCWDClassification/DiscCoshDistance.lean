module
public import MCWDClassification.DiscAutomorphismActionCompactness

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Algebraic form of the hyperbolic cosine of disc distance. This is the
quadratic kernel used to study centres of finite hyperbolic orbits. -/
theorem cosh_disc_distance (z w : unitDisc) :
    Real.cosh (RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ)) =
      1 + 2 * ‖(z : ℂ) - (w : ℂ)‖ ^ 2 /
        ((1 - ‖(z : ℂ)‖ ^ 2) * (1 - ‖(w : ℂ)‖ ^ 2)) := by
  have hz : ‖(z : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using z.property
  have hw : ‖(w : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using w.property
  have hz' : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  have hw' : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  rw [RiemannDynamics.hyperbolicDistDisk, Real.cosh_two_mul, Real.cosh_sq',
    Real.sinh_arsinh, div_pow, Real.sq_sqrt (le_of_lt (mul_pos hz' hw'))]
  ring

/-- Coordinate form, exposing the common quadratic denominator. -/
theorem cosh_disc_distance_coordinates (z w : unitDisc) :
    Real.cosh (RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ)) =
      ((1 + ‖(w : ℂ)‖ ^ 2) * (1 + ‖(z : ℂ)‖ ^ 2) -
        4 * ((z : ℂ).re * (w : ℂ).re + (z : ℂ).im * (w : ℂ).im)) /
        ((1 - ‖(z : ℂ)‖ ^ 2) * (1 - ‖(w : ℂ)‖ ^ 2)) := by
  have hz : ‖(z : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using z.property
  have hw : ‖(w : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using w.property
  have hz' : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  have hw' : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  rw [cosh_disc_distance]
  field_simp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

end MCWDClassification
