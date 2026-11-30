module
public import MCWDClassification.SurfaceJordanTriangleAttachment
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Radial coordinates on the punctured closed unit disk. The boundary
is precisely radius one, and no smooth collar theorem is assumed. -/
def closedUnitDiskRadialHomeomorph :
    {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} ≃ₜ Circle × Ioc (0 : ℝ) 1 := by
  let a : {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} ≃ₜ
      {z : ({0}ᶜ : Set ℂ) | ‖z.val‖ ≤ 1} := {
    toFun := fun z => ⟨⟨z.val.val, by simpa using z.property⟩,
      by
        change ‖z.val.val‖ ≤ 1
        simpa only [Metric.mem_closedBall,dist_zero_right] using z.val.property⟩
    invFun := fun z => ⟨⟨z.val.val,
      by
        simpa only [Metric.mem_closedBall,dist_zero_right] using
          (show ‖z.val.val‖ ≤ 1 from z.property)⟩,
      by
        change z.val.val ≠ 0
        exact z.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      have hc : Continuous (fun z : {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} =>
          z.val.val) := continuous_subtype_val.comp continuous_subtype_val
      exact (hc.subtype_mk (fun z => by simpa using z.property)).subtype_mk
        (fun z => by
          change ‖z.val.val‖ ≤ 1
          simpa only [Metric.mem_closedBall,dist_zero_right] using z.val.property)
    continuous_invFun := by
      have hc : Continuous (fun z : {z : ({0}ᶜ : Set ℂ) | ‖z.val‖ ≤ 1} =>
          z.val.val) := continuous_subtype_val.comp continuous_subtype_val
      exact (hc.subtype_mk (fun z => by
        simpa only [Metric.mem_closedBall,dist_zero_right] using
          (show ‖z.val.val‖ ≤ 1 from z.property))).subtype_mk
        (fun z => by change z.val.val ≠ 0; exact z.val.property) }
  let b := (homeomorphUnitSphereProd ℂ).subtype
    (p := fun z => ‖z.val‖ ≤ 1)
    (q := fun y => y.2.val ≤ 1) (fun z => by simp)
  let c : {y : Circle × Ioi (0 : ℝ) | y.2.val ≤ 1} ≃ₜ Circle × Ioc (0 : ℝ) 1 := {
    toFun := fun y => (y.val.1,⟨y.val.2.val,y.val.2.property,y.property⟩)
    invFun := fun y => ⟨(y.1,⟨y.2.val,y.2.property.1⟩),y.2.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)
    continuous_invFun := by
      exact (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _ }
  exact a.trans (b.trans c)

/-- The radius coordinate is the ordinary complex norm. -/
theorem closedUnitDiskRadialHomeomorph_radius
    (z : {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0}) :
    (closedUnitDiskRadialHomeomorph z).2.val = ‖z.val.val‖ := by
  change ‖z.val.val‖ / 1 = ‖z.val.val‖
  exact div_one _

/-- The inverse radial coordinates retain the prescribed direction and radius. -/
theorem closedUnitDiskRadialHomeomorph_symm_val
    (p : Circle × Ioc (0 : ℝ) 1) :
    (closedUnitDiskRadialHomeomorph.symm p).val.val = p.2.val • (p.1 : ℂ) := by
  rfl

/-- Boundary points have radius one in the very same disk coordinates. -/
theorem closedUnitDiskRadialHomeomorph_boundary
    (z : {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0}) :
    ‖z.val.val‖ = 1 ↔ (closedUnitDiskRadialHomeomorph z).2.val = 1 := by
  rw [closedUnitDiskRadialHomeomorph_radius]

/-- Removing the disk centre leaves an open neighbourhood of its whole boundary. -/
theorem isOpen_punctured_closedUnitDisk :
    IsOpen {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} :=
  isOpen_compl_singleton.preimage continuous_subtype_val

end MCWDClassification
#print axioms MCWDClassification.closedUnitDiskRadialHomeomorph
#print axioms MCWDClassification.closedUnitDiskRadialHomeomorph_radius
#print axioms MCWDClassification.closedUnitDiskRadialHomeomorph_symm_val
#print axioms MCWDClassification.closedUnitDiskRadialHomeomorph_boundary
#print axioms MCWDClassification.isOpen_punctured_closedUnitDisk
