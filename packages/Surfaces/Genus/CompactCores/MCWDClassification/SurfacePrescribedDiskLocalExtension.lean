module
public import MCWDClassification.SurfaceAmbientCapCoordinateAgreement

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Retain the same angular coordinate and scale only the radial normal
coordinate, exactly as in the actual cap/core matching construction. -/
theorem exists_scaled_fullPlaneArc_chart
    (ang : OpenPartialHomeomorph Circle ℝ) (p : Circle) (hp : p ∈ ang.source)
    (a : ℝ) (ha : 0 < a) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ,
      c.source = fullPlaneArcPatch ang ∧
      ∀ z : diskArcPatch ang, c z.val.val =
        complexHorizontalScaleHomeomorph a ha.ne' (diskArcHalfStripHomeomorph ang z).val := by
  obtain ⟨c,hcs,_hct,hcval⟩ := exists_fullPlaneArc_chart ang p hp
  let sc := complexHorizontalScaleHomeomorph a ha.ne'
  let c' := c.trans sc.toOpenPartialHomeomorph
  refine ⟨c',?_,?_⟩
  · ext z
    simp [c',hcs]
  · intro z
    change sc (c z.val.val) = sc (diskArcHalfStripHomeomorph ang z).val
    rw [hcval z]

/-- Exact cap-side seam data provides a local extension of the
prescribed closed-disk embedding across its rim. The forward agreement
and full reverse patch detection are both retained; no general arbitrary
embedded-disk extension theorem is assumed. -/
theorem exists_local_extension_of_exact_disk_coordinate
    {Y : Type*} [TopologicalSpace Y]
    (d : Metric.closedBall (0 : ℂ) 1 → Y)
    (e : OpenPartialHomeomorph Y ℂ)
    (ang : OpenPartialHomeomorph Circle ℝ)
    (p : Circle) (hp : p ∈ ang.source)
    (a : ℝ) (ha : 0 < a)
    (hpre : d ⁻¹' e.source = diskArcPatch ang)
    (hval : ∀ z : diskArcPatch ang, e (d z.val) =
      complexHorizontalScaleHomeomorph a ha.ne' (diskArcHalfStripHomeomorph ang z).val) :
    ∃ κ : OpenPartialHomeomorph ℂ Y,
      (p : ℂ) ∈ κ.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source → κ v.val = d v) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, d v ∈ κ.target → v.val ∈ κ.source) := by
  obtain ⟨c,hcs,hcval⟩ := exists_scaled_fullPlaneArc_chart ang p hp a ha
  let κ := c.trans e.symm
  have hpD : unitDiskBoundaryPoint p ∈ diskArcPatch ang :=
    (boundary_mem_diskArcPatch_iff ang p).mpr hp
  have hpE : d (unitDiskBoundaryPoint p) ∈ e.source :=
    (Set.ext_iff.mp hpre (unitDiskBoundaryPoint p)).mpr hpD
  have hpC : c p = e (d (unitDiskBoundaryPoint p)) :=
    (hcval ⟨unitDiskBoundaryPoint p,hpD⟩).trans (hval ⟨unitDiskBoundaryPoint p,hpD⟩).symm
  refine ⟨κ,?_,?_,?_⟩
  · change (p : ℂ) ∈ c.source ∧ c p ∈ e.target
    refine ⟨?_,?_⟩
    · rw [hcs]
      exact (mem_fullPlaneArcPatch_iff_diskArcPatch ang (unitDiskBoundaryPoint p)).mpr hpD
    · rw [hpC]
      exact e.map_source hpE
  · intro v hv
    have hvC : v.val ∈ c.source := hv.1
    have hvD : v ∈ diskArcPatch ang :=
      (mem_fullPlaneArcPatch_iff_diskArcPatch ang v).mp
        ((Set.ext_iff.mp hcs v.val).mp hvC)
    have hvE : d v ∈ e.source := (Set.ext_iff.mp hpre v).mpr hvD
    have hcv : c v.val = e (d v) :=
      (hcval ⟨v,hvD⟩).trans (hval ⟨v,hvD⟩).symm
    change e.symm (c v.val) = d v
    rw [hcv,e.left_inv hvE]
  · intro v hv
    have hvE : d v ∈ e.source := hv.1
    have hvD : v ∈ diskArcPatch ang := (Set.ext_iff.mp hpre v).mp hvE
    change v.val ∈ c.source ∧ c v.val ∈ e.target
    refine ⟨?_,?_⟩
    · rw [hcs]
      exact (mem_fullPlaneArcPatch_iff_diskArcPatch ang v).mpr hvD
    · rw [(hcval ⟨v,hvD⟩).trans (hval ⟨v,hvD⟩).symm]
      exact e.map_source hvE

end MCWDClassification
#print axioms MCWDClassification.exists_scaled_fullPlaneArc_chart
#print axioms MCWDClassification.exists_local_extension_of_exact_disk_coordinate
