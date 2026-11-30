module
public import MCWDClassification.DiscRadialHyperbolicIdentities

@[expose] public section
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The planar Gram identity converts equality in the radial dot-product
bound into vanishing determinant. -/
theorem complex_det_eq_zero_of_opposite_dot (z w : ℂ)
    (h : z.re * w.re + z.im * w.im = -‖z‖ * ‖w‖) :
    z.re * w.im - z.im * w.re = 0 := by
  have hg : (z.re * w.re + z.im * w.im) ^ 2 +
      (z.re * w.im - z.im * w.re) ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h] at hg
  nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]

/-- Hyperbolic distance equality through the origin forces Euclidean
collinearity of the two points with the origin. -/
theorem disc_triangle_through_zero_det (z w : unitDisc)
    (heq : RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) =
      RiemannDynamics.hyperbolicDistDisk 0 (z : ℂ) +
      RiemannDynamics.hyperbolicDistDisk 0 (w : ℂ)) :
    (z : ℂ).re * (w : ℂ).im - (z : ℂ).im * (w : ℂ).re = 0 :=
  complex_det_eq_zero_of_opposite_dot z w (disc_triangle_through_zero_dot z w heq)

end MCWDClassification
