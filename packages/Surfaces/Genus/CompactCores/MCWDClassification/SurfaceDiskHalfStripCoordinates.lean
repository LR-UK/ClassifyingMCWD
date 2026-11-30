module
public import MCWDClassification.SurfaceDiskArcCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- A boundary point regarded in the same closed disk used for the cap. -/
def unitDiskBoundaryPoint (p : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨p,by
    have h : ‖(p : ℂ)‖ = 1 := p.norm_coe
    simpa only [Metric.mem_closedBall,dist_zero_right,h] using (le_refl (1 : ℝ))⟩

/-- The prescribed direction of a disk boundary point is unchanged in radial coordinates. -/
theorem radial_boundary_direction (p : Circle) :
    ∃ hp : (unitDiskBoundaryPoint p).val ≠ 0,
      (closedUnitDiskRadialHomeomorph ⟨unitDiskBoundaryPoint p,hp⟩).1 = p := by
  have hn : ‖(p : ℂ)‖ = 1 := p.norm_coe
  have hp : (unitDiskBoundaryPoint p).val ≠ 0 := by
    change (p : ℂ) ≠ 0
    intro h
    simp [h] at hn
  refine ⟨hp,?_⟩
  apply Subtype.ext
  change ((homeomorphUnitSphereProd ℂ) ⟨(p : ℂ),by simp⟩).1.val = (p : ℂ)
  simp only [homeomorphUnitSphereProd_apply_fst_coe,hn,inv_one,one_smul]

/-- The disk sector contains exactly the specified open arc of its boundary circle. -/
theorem boundary_mem_diskArcPatch_iff
    (e : OpenPartialHomeomorph Circle ℝ) (p : Circle) :
    unitDiskBoundaryPoint p ∈ diskArcPatch e ↔ p ∈ e.source := by
  obtain ⟨hp,hd⟩ := radial_boundary_direction p
  constructor
  · rintro ⟨z,hz,hzp⟩
    have heq : z = ⟨unitDiskBoundaryPoint p,hp⟩ := Subtype.ext hzp
    change (closedUnitDiskRadialHomeomorph z).1 ∈ e.source at hz
    simpa only [heq,hd] using hz
  · intro h
    refine ⟨⟨unitDiskBoundaryPoint p,hp⟩,?_,rfl⟩
    change (closedUnitDiskRadialHomeomorph ⟨unitDiskBoundaryPoint p,hp⟩).1 ∈ e.source
    simpa only [hd] using h

/-- Angular coordinate and radius become a lower half-strip in the complex plane. -/
def angularRadiusHalfStripHomeomorph (I : Set ℝ) :
    I × Ioc (0 : ℝ) 1 ≃ₜ
      {z : ℂ | -1 < z.re ∧ z.re ≤ 0 ∧ z.im ∈ I} where
  toFun p := ⟨⟨p.2.val - 1,p.1.val⟩,by
    change -1 < p.2.val - 1 ∧ p.2.val - 1 ≤ 0 ∧ p.1.val ∈ I
    exact ⟨by linarith [p.2.property.1],by linarith [p.2.property.2],p.1.property⟩⟩
  invFun z := (⟨z.val.im,z.property.2.2⟩,
    ⟨z.val.re + 1,by
      exact ⟨by linarith [z.property.1],by linarith [z.property.2.1]⟩⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change p.2.val - 1 + 1 = p.2.val
      ring
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · change z.val.re + 1 - 1 = z.val.re
      ring
    · rfl
  continuous_toFun := by
    have hc : Continuous (fun p : I × Ioc (0 : ℝ) 1 =>
        (p.2.val - 1,p.1.val)) := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp hc).subtype_mk
      (fun p => by
        change -1 < p.2.val - 1 ∧ p.2.val - 1 ≤ 0 ∧ p.1.val ∈ I
        exact ⟨by linarith [p.2.property.1],by linarith [p.2.property.2],p.1.property⟩)
  continuous_invFun := by fun_prop

/-- Actual coordinates on an open disk sector, ready to match the
core's right-half-plane coordinates at the boundary. -/
def diskArcHalfStripHomeomorph (e : OpenPartialHomeomorph Circle ℝ) :
    diskArcPatch e ≃ₜ {z : ℂ | -1 < z.re ∧ z.re ≤ 0 ∧ z.im ∈ e.target} :=
  (diskArcPatchHomeomorph e).trans (angularRadiusHalfStripHomeomorph e.target)

/-- The normal coordinate is norm minus one; it vanishes exactly on the boundary. -/
theorem diskArcHalfStripHomeomorph_re
    (e : OpenPartialHomeomorph Circle ℝ) (z : diskArcPatch e) :
    (diskArcHalfStripHomeomorph e z).val.re = ‖z.val.val‖ - 1 := by
  change (diskArcPatchHomeomorph e z).2.val - 1 = ‖z.val.val‖ - 1
  rw [diskArcPatchHomeomorph_radius]

end MCWDClassification
#print axioms MCWDClassification.unitDiskBoundaryPoint
#print axioms MCWDClassification.radial_boundary_direction
#print axioms MCWDClassification.boundary_mem_diskArcPatch_iff
#print axioms MCWDClassification.angularRadiusHalfStripHomeomorph
#print axioms MCWDClassification.diskArcHalfStripHomeomorph
#print axioms MCWDClassification.diskArcHalfStripHomeomorph_re
