module
public import MCWDClassification.SurfaceDiskBoundaryCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- The whole-cap homeomorphism restricts to the already fixed boundary
homeomorphism, including the actual point in the closed disk. -/
theorem surfaceTriangleDiskHomeomorph_boundary_point (p : boundary (Fin 3)) :
    surfaceTriangleDiskHomeomorph p.val =
      unitDiskBoundaryPoint (surfaceTriangleBoundaryCircleHomeomorph p) := by
  apply Subtype.ext
  exact (surfaceTriangleBoundaryCircleHomeomorph_val p).symm

/-- The actual open triangle patch over a specified boundary-circle chart. -/
def triangleArcPatch (e : OpenPartialHomeomorph Circle ℝ) :
    Set (coordinateSet ℝ (Fin 3)) :=
  surfaceTriangleDiskHomeomorph ⁻¹' diskArcPatch e

/-- The cap-side sector is open in the actual attached triangle. -/
theorem isOpen_triangleArcPatch (e : OpenPartialHomeomorph Circle ℝ) :
    IsOpen (triangleArcPatch e) :=
  (isOpen_diskArcPatch e).preimage surfaceTriangleDiskHomeomorph.continuous

/-- The cap-side coordinate on exactly the triangle used by the Euler
calculation. Its boundary values use that same triangle's parametrization. -/
def triangleArcHalfStripHomeomorph (e : OpenPartialHomeomorph Circle ℝ) :
    triangleArcPatch e ≃ₜ {z : ℂ | -1 < z.re ∧ z.re ≤ 0 ∧ z.im ∈ e.target} :=
  (surfaceTriangleDiskHomeomorph.subtype
    (p := fun x => x ∈ triangleArcPatch e)
    (q := fun z => z ∈ diskArcPatch e) (fun _ => Iff.rfl)).trans
    (diskArcHalfStripHomeomorph e)

/-- The actual triangle boundary meets the sector precisely over the
specified open angular-chart source. -/
theorem boundary_mem_triangleArcPatch_iff
    (e : OpenPartialHomeomorph Circle ℝ) (p : boundary (Fin 3)) :
    p.val ∈ triangleArcPatch e ↔ surfaceTriangleBoundaryCircleHomeomorph p ∈ e.source := by
  change surfaceTriangleDiskHomeomorph p.val ∈ diskArcPatch e ↔ _
  rw [surfaceTriangleDiskHomeomorph_boundary_point,boundary_mem_diskArcPatch_iff]

/-- Exact agreement with the prescribed boundary coordinate at the seam. -/
theorem triangleArcHalfStripHomeomorph_boundary
    (e : OpenPartialHomeomorph Circle ℝ) (p : boundary (Fin 3))
    (hp : surfaceTriangleBoundaryCircleHomeomorph p ∈ e.source) :
    (triangleArcHalfStripHomeomorph e
      ⟨p.val,(boundary_mem_triangleArcPatch_iff e p).mpr hp⟩).val =
        Complex.mk 0 (e (surfaceTriangleBoundaryCircleHomeomorph p)) := by
  let z : triangleArcPatch e :=
    ⟨p.val,(boundary_mem_triangleArcPatch_iff e p).mpr hp⟩
  let u : diskArcPatch e := ⟨surfaceTriangleDiskHomeomorph z.val,z.property⟩
  have hu : u =
      ⟨unitDiskBoundaryPoint (surfaceTriangleBoundaryCircleHomeomorph p),
        (boundary_mem_diskArcPatch_iff e _).mpr hp⟩ :=
    Subtype.ext (surfaceTriangleDiskHomeomorph_boundary_point p)
  change (diskArcHalfStripHomeomorph e u).val = _
  rw [hu]
  exact diskArcHalfStripHomeomorph_boundary e _ hp

end MCWDClassification
#print axioms MCWDClassification.surfaceTriangleDiskHomeomorph_boundary_point
#print axioms MCWDClassification.triangleArcPatch
#print axioms MCWDClassification.isOpen_triangleArcPatch
#print axioms MCWDClassification.triangleArcHalfStripHomeomorph
#print axioms MCWDClassification.boundary_mem_triangleArcPatch_iff
#print axioms MCWDClassification.triangleArcHalfStripHomeomorph_boundary
