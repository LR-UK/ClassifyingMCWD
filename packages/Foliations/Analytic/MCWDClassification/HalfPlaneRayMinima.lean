module
public import MCWDClassification.HalfPlaneOrbitMinima
public import MCWDClassification.LogStripCoordinates

@[expose] public section
open Metric
namespace MCWDClassification

/-- Positive dilation along a ray in the upper half-plane. -/
def halfPlaneRayScale (w : UpperHalfPlane) (t : ℝ) (ht : 0 < t) : UpperHalfPlane :=
  UpperHalfPlane.mk ⟨t * w.re, t * w.im⟩ (mul_pos ht w.im_pos)

/-- The change in hyperbolic distance along a dilation orbit is controlled
by the two moduli. This is the metric calculation behind the strip case. -/
theorem halfPlane_ray_distance_le_iff (z w : UpperHalfPlane) (t : ℝ) (ht : 0 < t) :
    dist z w ≤ dist z (halfPlaneRayScale w t ht) ↔
      0 ≤ (t - 1) * (t * Complex.normSq (w : ℂ) - Complex.normSq (z : ℂ)) := by
  have hd : 0 < 2 * z.im * w.im * t := by positivity
  have hformula : Real.cosh (dist z (halfPlaneRayScale w t ht)) - Real.cosh (dist z w) =
      ((t - 1) * (t * Complex.normSq (w : ℂ) - Complex.normSq (z : ℂ))) /
        (2 * z.im * w.im * t) := by
    rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist]
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    dsimp [halfPlaneRayScale]
    field_simp
    ring
  have hle : dist z w ≤ dist z (halfPlaneRayScale w t ht) ↔
      0 ≤ Real.cosh (dist z (halfPlaneRayScale w t ht)) - Real.cosh (dist z w) := by
    rw [sub_nonneg, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  rw [hle, hformula, le_div_iff₀ hd, zero_mul]

/-- A point on a dilation orbit is nearest precisely when its modulus
matches that of the other point. Under logarithm these are the vertical
leaves perpendicular to the strip's horizontal translation orbits. -/
theorem halfPlane_ray_orbit_minimiser_iff (z w : UpperHalfPlane) :
    (∀ (t : ℝ) (ht : 0 < t), dist z w ≤ dist z (halfPlaneRayScale w t ht)) ↔
      ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
  have hA : 0 < Complex.normSq (z : ℂ) := by
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [z.im_pos, sq_nonneg z.re]
  have hB : 0 < Complex.normSq (w : ℂ) := by
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [w.im_pos, sq_nonneg w.re]
  have hnorm : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ ↔
      Complex.normSq (z : ℂ) = Complex.normSq (w : ℂ) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hnorm]
  constructor
  · intro h
    let A := Complex.normSq (z : ℂ)
    let B := Complex.normSq (w : ℂ)
    let t := (A + B) / (2 * B)
    have ht : 0 < t := div_pos (add_pos hA hB) (mul_pos (by norm_num) hB)
    have hh := (halfPlane_ray_distance_le_iff z w t ht).mp (h t ht)
    have hmul : t * (2 * B) = A + B := div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) hB))
    change 0 ≤ (t - 1) * (t * B - A) at hh
    change A = B
    nlinarith [sq_nonneg (t - 1)]
  · intro h t ht
    apply (halfPlane_ray_distance_le_iff z w t ht).mpr
    rw [h]
    nlinarith [mul_nonneg (sq_nonneg (t - 1)) hB.le]

/-- In the logarithmic strip coordinate, the ray-minimum criterion is
exactly equality of real coordinates, as required for perpendicular leaves. -/
theorem halfPlane_ray_orbit_minimiser_iff_log_real_eq (z w : UpperHalfPlane) :
    (∀ (t : ℝ) (ht : 0 < t), dist z w ≤ dist z (halfPlaneRayScale w t ht)) ↔
      (Complex.log (z : ℂ)).re = (Complex.log (w : ℂ)).re := by
  rw [halfPlane_ray_orbit_minimiser_iff, Complex.log_re, Complex.log_re]
  exact (Real.log_injOn_pos.eq_iff (norm_pos_iff.mpr z.ne_zero)
    (norm_pos_iff.mpr w.ne_zero)).symm

end MCWDClassification


