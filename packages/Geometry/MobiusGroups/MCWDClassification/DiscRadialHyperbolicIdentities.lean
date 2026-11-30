module
public import MCWDClassification.DiscCoshDistance

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Radial hyperbolic cosine in terms of the Euclidean radius. -/
theorem cosh_disc_distance_zero (z : unitDisc) :
    Real.cosh (RiemannDynamics.hyperbolicDistDisk 0 (z : ℂ)) =
      (1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2) := by
  simpa [discZero] using cosh_disc_distance_coordinates discZero z

/-- Radial hyperbolic sine, with its sign fixed by nonnegative distance. -/
theorem sinh_disc_distance_zero (z : unitDisc) :
    Real.sinh (RiemannDynamics.hyperbolicDistDisk 0 (z : ℂ)) =
      2 * ‖(z : ℂ)‖ / (1 - ‖(z : ℂ)‖ ^ 2) := by
  have hz : ‖(z : ℂ)‖ < 1 := by simpa [unitDisc, mem_ball] using z.property
  have hd : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  have hc := (eq_div_iff (ne_of_gt hd)).mp (cosh_disc_distance_zero z)
  have hc2 := congrArg (fun x : ℝ => x ^ 2) hc
  have hid := congrArg (fun x : ℝ => x * (1 - ‖(z : ℂ)‖ ^ 2) ^ 2)
    (Real.cosh_sq' (RiemannDynamics.hyperbolicDistDisk 0 (z : ℂ)))
  have hs : 0 ≤ Real.sinh (RiemannDynamics.hyperbolicDistDisk 0 (z : ℂ)) :=
    Real.sinh_nonneg_iff.mpr (RiemannDynamics.hyperbolicDistDisk_nonneg _ _)
  apply (eq_div_iff (ne_of_gt hd)).mpr
  nlinarith [mul_nonneg hs hd.le, norm_nonneg (z : ℂ)]

/-- A hyperbolic triangle whose distance equality passes through the origin
has opposite Euclidean radial directions, expressed as an inner-product identity. -/
theorem disc_triangle_through_zero_dot (z w : unitDisc)
    (heq : RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) =
      RiemannDynamics.hyperbolicDistDisk 0 (z : ℂ) +
      RiemannDynamics.hyperbolicDistDisk 0 (w : ℂ)) :
    (z : ℂ).re * (w : ℂ).re + (z : ℂ).im * (w : ℂ).im =
      -‖(z : ℂ)‖ * ‖(w : ℂ)‖ := by
  have hz : ‖(z : ℂ)‖ < 1 := by simpa [unitDisc, mem_ball] using z.property
  have hw : ‖(w : ℂ)‖ < 1 := by simpa [unitDisc, mem_ball] using w.property
  have hdz : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  have hdw : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  have h := congrArg Real.cosh heq
  rw [cosh_disc_distance_coordinates, Real.cosh_add,
    cosh_disc_distance_zero, cosh_disc_distance_zero,
    sinh_disc_distance_zero, sinh_disc_distance_zero] at h
  field_simp at h
  nlinarith

end MCWDClassification
