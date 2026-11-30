module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

@[expose] public section
open Metric
namespace MCWDClassification

/-- Equality in the distance bound between horizontal translation orbits
occurs exactly on a vertical line, the perpendicular foliation in the
parabolic model. -/
theorem halfPlane_distance_eq_vertical_bound_iff (z w : UpperHalfPlane) :
    dist z w = dist (Real.log z.im) (Real.log w.im) ↔ z.re = w.re := by
  constructor
  · intro h
    let v : UpperHalfPlane := UpperHalfPlane.mk ⟨z.re, w.im⟩ w.im_pos
    have hv : dist z v = dist (Real.log z.im) (Real.log w.im) :=
      UpperHalfPlane.dist_of_re_eq rfl
    have hc := congrArg Real.cosh (h.trans hv.symm)
    rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist] at hc
    have hvim : v.im = w.im := rfl
    rw [hvim] at hc
    have hd : 2 * z.im * w.im ≠ 0 := ne_of_gt (by positivity)
    have hs : dist (z : ℂ) (w : ℂ) ^ 2 = dist (z : ℂ) (v : ℂ) ^ 2 :=
      (div_left_inj' hd).mp (add_left_cancel hc)
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_sub] at hs
    dsimp [v] at hs
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hs
    nlinarith [sq_nonneg (z.re - w.re)]
  · exact UpperHalfPlane.dist_of_re_eq

/-- Among points at a prescribed height, a point minimises distance from
z precisely when it lies vertically above or below z. -/
theorem halfPlane_horizontal_orbit_minimiser_iff (z w : UpperHalfPlane) :
    (∀ v : UpperHalfPlane, v.im = w.im → dist z w ≤ dist z v) ↔ z.re = w.re := by
  constructor
  · intro h
    let v : UpperHalfPlane := UpperHalfPlane.mk ⟨z.re, w.im⟩ w.im_pos
    have hv : dist z v = dist (Real.log z.im) (Real.log w.im) :=
      UpperHalfPlane.dist_of_re_eq rfl
    apply (halfPlane_distance_eq_vertical_bound_iff z w).mp
    exact le_antisymm ((h v rfl).trans_eq hv) (UpperHalfPlane.dist_log_im_le z w)
  · intro h v hv
    rw [UpperHalfPlane.dist_of_re_eq h, ← hv]
    exact UpperHalfPlane.dist_log_im_le z v

end MCWDClassification

