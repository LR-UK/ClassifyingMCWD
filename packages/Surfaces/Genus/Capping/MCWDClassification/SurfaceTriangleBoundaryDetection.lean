module
public import MCWDClassification.SurfaceTriangleSeamCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- The very same whole-cap homeomorphism detects the actual triangle
boundary by the unit-circle equation. -/
theorem surfaceTriangleDiskHomeomorph_norm_eq_one_iff
    (x : coordinateSet ℝ (Fin 3)) :
    ‖(surfaceTriangleDiskHomeomorph x).val‖ = 1 ↔ x ∈ boundary (Fin 3) := by
  simpa only [mem_sphere_zero_iff_norm,surfaceTriangleDiskHomeomorph] using
    (stdSimplexNormedBallHomeomorph_mem_sphere_iff triangleComplexCoordinateEquiv x)

/-- A point of the actual cap lies on the glued boundary precisely when
its normal seam coordinate vanishes. This supplies the inverse-overlap
test for the local pushout chart. -/
theorem triangleArcHalfStripHomeomorph_re_eq_zero_iff
    (e : OpenPartialHomeomorph Circle ℝ) (x : triangleArcPatch e) :
    (triangleArcHalfStripHomeomorph e x).val.re = 0 ↔
      x.val ∈ boundary (Fin 3) := by
  change (diskArcHalfStripHomeomorph e
    ⟨surfaceTriangleDiskHomeomorph x.val,x.property⟩).val.re = 0 ↔ _
  rw [diskArcHalfStripHomeomorph_re_eq_zero_iff,
    surfaceTriangleDiskHomeomorph_norm_eq_one_iff]

end MCWDClassification
#print axioms MCWDClassification.surfaceTriangleDiskHomeomorph_norm_eq_one_iff
#print axioms MCWDClassification.triangleArcHalfStripHomeomorph_re_eq_zero_iff
