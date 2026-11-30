module
public import MCWDClassification.HalfPlaneRayMinima
public import MCWDClassification.DiscMetric
public import RiemannDynamics.Hyperbolic.DiskModel.DiskMetric

@[expose] public section
open Set Metric AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- RiemannDynamics' Cayley map packaged on the disc subtype. -/
def discHalfPlane (a : unitDisc) : UpperHalfPlane :=
  RiemannDynamics.diskToHalfPlane a.property

/-- Its inverse, retaining the proof that the image lies in the disc. -/
def halfPlaneDisc (a : UpperHalfPlane) : unitDisc :=
  ⟨RiemannDynamics.halfPlaneToCayley a, RiemannDynamics.halfPlaneToCayley_mem_ball a.im_pos⟩

theorem discHalfPlane_halfPlaneDisc (a : UpperHalfPlane) :
    discHalfPlane (halfPlaneDisc a) = a := by
  apply UpperHalfPlane.ext
  exact RiemannDynamics.cayleyToHalfPlane_halfPlaneToCayley a.im_pos

theorem halfPlaneDisc_discHalfPlane (a : unitDisc) :
    halfPlaneDisc (discHalfPlane a) = a := by
  apply Subtype.ext
  exact RiemannDynamics.halfPlaneToCayley_cayleyToHalfPlane a.property

/-- The metric bridge is the existing RiemannDynamics theorem; no new
normalisation of hyperbolic distance is introduced. -/
theorem disc_distance_eq_halfPlane_distance (a b : unitDisc) :
    RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) =
      dist (discHalfPlane a) (discHalfPlane b) :=
  RiemannDynamics.hyperbolicDistDisk_eq_upperHalfPlane_dist a.property b.property

/-- The parabolic perpendicular-leaf minimum criterion in the disc metric,
using the canonical Cayley coordinate. -/
theorem disc_horizontal_model_minimiser_iff (a b : unitDisc) :
    (∀ c : unitDisc, (discHalfPlane c).im = (discHalfPlane b).im →
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ)) ↔
      (discHalfPlane a).re = (discHalfPlane b).re := by
  constructor
  · intro h
    apply (halfPlane_horizontal_orbit_minimiser_iff (discHalfPlane a) (discHalfPlane b)).mp
    intro v hv
    have hc : (discHalfPlane (halfPlaneDisc v)).im = (discHalfPlane b).im := by
      simpa only [discHalfPlane_halfPlaneDisc] using hv
    have hd := h (halfPlaneDisc v) hc
    simpa only [disc_distance_eq_halfPlane_distance, discHalfPlane_halfPlaneDisc] using hd
  · intro h c hc
    rw [disc_distance_eq_halfPlane_distance, disc_distance_eq_halfPlane_distance]
    exact (halfPlane_horizontal_orbit_minimiser_iff (discHalfPlane a) (discHalfPlane b)).mpr h
      (discHalfPlane c) hc

/-- The strip perpendicular-leaf criterion in the disc metric, through
Cayley followed by the principal logarithm. -/
theorem disc_strip_model_minimiser_iff (a b : unitDisc) :
    (∀ (t : ℝ) (ht : 0 < t),
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ)
          (halfPlaneDisc (halfPlaneRayScale (discHalfPlane b) t ht) : ℂ)) ↔
      (Complex.log (discHalfPlane a : ℂ)).re = (Complex.log (discHalfPlane b : ℂ)).re := by
  simp only [disc_distance_eq_halfPlane_distance, discHalfPlane_halfPlaneDisc]
  exact halfPlane_ray_orbit_minimiser_iff_log_real_eq (discHalfPlane a) (discHalfPlane b)

/-- Horizontal levels in logarithmic coordinates are exactly positive
scaling orbits in the upper half-plane. -/
theorem halfPlane_same_log_im_iff_ray (v w : UpperHalfPlane) :
    (Complex.log (v : ℂ)).im = (Complex.log (w : ℂ)).im ↔
      ∃ (t : ℝ) (ht : 0 < t), v = halfPlaneRayScale w t ht := by
  have hcoe (t : ℝ) (ht : 0 < t) :
      (halfPlaneRayScale w t ht : ℂ) = (t : ℂ) * (w : ℂ) := by
    apply Complex.ext <;> simp [halfPlaneRayScale, Complex.mul_re, Complex.mul_im]
  constructor
  · intro h
    have ha : Complex.arg (w : ℂ) = Complex.arg (v : ℂ) := by
      simpa only [Complex.log_im] using h.symm
    have he := (Complex.arg_eq_arg_iff w.ne_zero v.ne_zero).mp ha
    let t := ‖(v : ℂ)‖ / ‖(w : ℂ)‖
    have ht : 0 < t := div_pos (norm_pos_iff.mpr v.ne_zero) (norm_pos_iff.mpr w.ne_zero)
    refine ⟨t, ht, ?_⟩
    apply UpperHalfPlane.ext
    rw [hcoe]
    simpa only [t, Complex.ofReal_div] using he.symm
  · rintro ⟨t, ht, rfl⟩
    rw [Complex.log_im, Complex.log_im, hcoe]
    exact Complex.arg_real_mul _ ht

/-- In the disc's logarithmic Cayley coordinate, a pair attains the minimum
between horizontal levels exactly when its real coordinates agree. -/
theorem disc_strip_level_minimiser_iff (a b : unitDisc) :
    (∀ c : unitDisc,
      (Complex.log (discHalfPlane c : ℂ)).im = (Complex.log (discHalfPlane b : ℂ)).im →
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ)) ↔
      (Complex.log (discHalfPlane a : ℂ)).re = (Complex.log (discHalfPlane b : ℂ)).re := by
  constructor
  · intro h
    apply (disc_strip_model_minimiser_iff a b).mp
    intro t ht
    apply h
    rw [discHalfPlane_halfPlaneDisc]
    exact (halfPlane_same_log_im_iff_ray _ _).mpr ⟨t, ht, rfl⟩
  · intro h c hc
    obtain ⟨t, ht, he⟩ := (halfPlane_same_log_im_iff_ray _ _).mp hc
    have hd := (disc_strip_model_minimiser_iff a b).mpr h t ht
    have hinv : halfPlaneDisc (halfPlaneRayScale (discHalfPlane b) t ht) = c := by
      rw [← he, halfPlaneDisc_discHalfPlane]
    simpa only [hinv] using hd

end MCWDClassification

