module
public import MCWDClassification.BoundaryCoordinateMetric

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- The strip-coordinate minimum criterion on the half-plane, expressed
using levels rather than a parametrisation of the dilation orbit. -/
theorem halfPlane_log_level_minimiser_iff (z w : UpperHalfPlane) :
    (∀ v : UpperHalfPlane, (Complex.log (v : ℂ)).im = (Complex.log (w : ℂ)).im →
      dist z w ≤ dist z v) ↔
      (Complex.log (z : ℂ)).re = (Complex.log (w : ℂ)).re := by
  constructor
  · intro h
    apply (halfPlane_ray_orbit_minimiser_iff_log_real_eq z w).mp
    intro t ht
    exact h _ ((halfPlane_same_log_im_iff_ray _ _).mpr ⟨t, ht, rfl⟩)
  · intro h v hv
    obtain ⟨t, ht, rfl⟩ := (halfPlane_same_log_im_iff_ray _ _).mp hv
    exact (halfPlane_ray_orbit_minimiser_iff_log_real_eq z w).mpr h t ht

/-- The perpendicular-leaf minimum criterion for the boundary-normalised
half-plane coordinates used by the parabolic classification. -/
theorem boundaryHalfPlane_level_minimiser_iff (a : Circle) (x : ℝ) (z w : unitDisc) :
    (∀ v : unitDisc, (boundaryHalfPlane a x v).im = (boundaryHalfPlane a x w).im →
      RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (z : ℂ) (v : ℂ)) ↔
      (boundaryHalfPlane a x z).re = (boundaryHalfPlane a x w).re := by
  constructor
  · intro h
    apply (halfPlane_horizontal_orbit_minimiser_iff _ _).mp
    intro v hv
    obtain ⟨b, rfl⟩ := boundaryHalfPlane_surjective a x v
    simpa only [boundaryHalfPlane_distance a x] using h b hv
  · intro h v hv
    rw [boundaryHalfPlane_distance a x, boundaryHalfPlane_distance a x]
    exact (halfPlane_horizontal_orbit_minimiser_iff _ _).mpr h _ hv

/-- The perpendicular-leaf minimum criterion in the actual boundary-strip
coordinate of the hyperbolic classification. -/
theorem boundaryStrip_level_minimiser_iff (a : Circle) (x : ℝ) (z w : unitDisc) :
    (∀ v : unitDisc, (boundaryStrip a x v).im = (boundaryStrip a x w).im →
      RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (z : ℂ) (v : ℂ)) ↔
      (boundaryStrip a x z).re = (boundaryStrip a x w).re := by
  constructor
  · intro h
    apply (halfPlane_log_level_minimiser_iff (boundaryHalfPlane a x z) (boundaryHalfPlane a x w)).mp
    intro v hv
    obtain ⟨b, rfl⟩ := boundaryHalfPlane_surjective a x v
    have hb : (boundaryStrip a x b).im = (boundaryStrip a x w).im := hv
    simpa only [boundaryHalfPlane_distance a x] using h b hb
  · intro h v hv
    rw [boundaryHalfPlane_distance a x, boundaryHalfPlane_distance a x]
    exact (halfPlane_log_level_minimiser_iff (boundaryHalfPlane a x z) (boundaryHalfPlane a x w)).mpr h (boundaryHalfPlane a x v) hv

end MCWDClassification


