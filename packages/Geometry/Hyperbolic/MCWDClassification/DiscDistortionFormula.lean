module
public import MCWDClassification.DiscDividedDifferenceBound
public import BoundedWanderingDomains.DiscMetric
public import BoundedWanderingDomains.Surfaces.PointedCoveringDiscs

@[expose] public section
open Set Metric Complex
noncomputable section
namespace MCWDClassification

/-- The diagonal divided-difference modulus is the usual density-ratio
expression for the hyperbolic distortion of a disc map. -/
theorem norm_discDividedDifference_self (f : ℂ → ℂ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hfw : f w ∈ ball (0 : ℂ) 1) :
    ‖discDividedDifference f w w‖ =
      AreaDeficit.discDensity (f w) * ‖deriv f w‖ / AreaDeficit.discDensity w := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hfw1 : ‖f w‖ < 1 := mem_ball_zero_iff.mp hfw
  have ha : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hb : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
  have hnorm (z : ℂ) (hz : 0 < 1 - ‖z‖ ^ 2) :
      ‖(1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖z‖ ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hz]
  rw [discDividedDifference_self, norm_div, norm_mul, hnorm w ha, hnorm (f w) hb]
  unfold AreaDeficit.discDensity AreaDeficit.discDenom
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  field_simp [ne_of_gt ha, ne_of_gt hb]

end MCWDClassification

