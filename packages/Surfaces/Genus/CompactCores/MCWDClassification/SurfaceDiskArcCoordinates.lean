module
public import MCWDClassification.SurfaceDiskBoundaryCollar
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The radial sector over a specified open circle-chart source, still
regarded in the punctured closed disk. -/
def diskArcRadialSource (e : OpenPartialHomeomorph Circle ℝ) :
    Set {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} :=
  {z | (closedUnitDiskRadialHomeomorph z).1 ∈ e.source}

/-- The corresponding actual open subset of the closed disk. -/
def diskArcPatch (e : OpenPartialHomeomorph Circle ℝ) :
    Set (Metric.closedBall (0 : ℂ) 1) :=
  Subtype.val '' diskArcRadialSource e

/-- The sector is open even at its points on the boundary circle. -/
theorem isOpen_diskArcPatch (e : OpenPartialHomeomorph Circle ℝ) :
    IsOpen (diskArcPatch e) := by
  apply isOpen_punctured_closedUnitDisk.isOpenMap_subtype_val
  exact e.open_source.preimage
    (continuous_fst.comp closedUnitDiskRadialHomeomorph.continuous)

/-- Angular coordinates from any chosen circle chart extend across the
actual disk sector by retaining the ordinary radius. -/
def diskArcPatchHomeomorph (e : OpenPartialHomeomorph Circle ℝ) :
    diskArcPatch e ≃ₜ e.target × Ioc (0 : ℝ) 1 := by
  let hrad := closedUnitDiskRadialHomeomorph.subtype
    (p := fun z => z ∈ diskArcRadialSource e)
    (q := fun p => p.1 ∈ e.source) (fun _ => Iff.rfl)
  let hsplit : {p : Circle × Ioc (0 : ℝ) 1 | p.1 ∈ e.source} ≃ₜ
      e.source × Ioc (0 : ℝ) 1 := {
    toFun := fun p => (⟨p.val.1,p.property⟩,p.val.2)
    invFun := fun p => ⟨(p.1.val,p.2),p.1.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    continuous_invFun := by
      exact ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
  let himage := (IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val :
      {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} → Metric.closedBall (0 : ℂ) 1)
    ).homeomorphImage (diskArcRadialSource e)
  exact himage.symm.trans (hrad.trans
    (hsplit.trans (e.toHomeomorphSourceTarget.prodCongr (Homeomorph.refl _))))

/-- The same extended coordinates have the ordinary norm as their radius. -/
theorem diskArcPatchHomeomorph_radius
    (e : OpenPartialHomeomorph Circle ℝ) (z : diskArcPatch e) :
    (diskArcPatchHomeomorph e z).2.val = ‖z.val.val‖ := by
  let hz := (IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val :
      {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} → Metric.closedBall (0 : ℂ) 1)
    ).homeomorphImage (diskArcRadialSource e)
  let a := hz.symm z
  have ha : a.val.val = z.val := congrArg Subtype.val (hz.apply_symm_apply z)
  change (closedUnitDiskRadialHomeomorph a.val).2.val = ‖z.val.val‖
  rw [closedUnitDiskRadialHomeomorph_radius,ha]

end MCWDClassification
#print axioms MCWDClassification.diskArcRadialSource
#print axioms MCWDClassification.diskArcPatch
#print axioms MCWDClassification.isOpen_diskArcPatch
#print axioms MCWDClassification.diskArcPatchHomeomorph
#print axioms MCWDClassification.diskArcPatchHomeomorph_radius
