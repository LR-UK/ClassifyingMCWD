module
public import MCWDClassification.SurfaceDiskHalfStripCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The extension across a disk sector agrees exactly with the given
circle chart on its boundary arc. These are coordinates on the original
disk, not an independently chosen boundary parametrization. -/
theorem diskArcHalfStripHomeomorph_boundary
    (e : OpenPartialHomeomorph Circle ℝ) (p : Circle) (hp : p ∈ e.source) :
    (diskArcHalfStripHomeomorph e
      ⟨unitDiskBoundaryPoint p,(boundary_mem_diskArcPatch_iff e p).mpr hp⟩).val =
        Complex.mk 0 (e p) := by
  let z : diskArcPatch e :=
    ⟨unitDiskBoundaryPoint p,(boundary_mem_diskArcPatch_iff e p).mpr hp⟩
  apply Complex.ext
  · change (diskArcHalfStripHomeomorph e z).val.re = 0
    rw [diskArcHalfStripHomeomorph_re]
    change ‖(p : ℂ)‖ - 1 = 0
    rw [p.norm_coe,sub_self]
  · let hz := (IsEmbedding.subtypeVal :
      IsEmbedding (Subtype.val :
        {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} → Metric.closedBall (0 : ℂ) 1)
      ).homeomorphImage (diskArcRadialSource e)
    let a := hz.symm z
    have ha : a.val.val = unitDiskBoundaryPoint p :=
      congrArg Subtype.val (hz.apply_symm_apply z)
    obtain ⟨hn,hd⟩ := radial_boundary_direction p
    have ha' : a.val = ⟨unitDiskBoundaryPoint p,hn⟩ := Subtype.ext ha
    change e (closedUnitDiskRadialHomeomorph a.val).1 = e p
    rw [ha',hd]

/-- Zero normal coordinate detects exactly the original disk boundary. -/
theorem diskArcHalfStripHomeomorph_re_eq_zero_iff
    (e : OpenPartialHomeomorph Circle ℝ) (z : diskArcPatch e) :
    (diskArcHalfStripHomeomorph e z).val.re = 0 ↔ ‖z.val.val‖ = 1 := by
  rw [diskArcHalfStripHomeomorph_re,sub_eq_zero]

end MCWDClassification
#print axioms MCWDClassification.diskArcHalfStripHomeomorph_boundary
#print axioms MCWDClassification.diskArcHalfStripHomeomorph_re_eq_zero_iff
