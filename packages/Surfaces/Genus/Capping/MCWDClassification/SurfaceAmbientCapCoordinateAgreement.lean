module
public import MCWDClassification.SurfaceFullPlaneArcCoordinates
public import MCWDClassification.SurfaceCapNormalScale

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Restricting the full ambient sector to the prescribed closed disk
recovers exactly the cap sector. -/
theorem mem_fullPlaneArcPatch_iff_diskArcPatch
    (e : OpenPartialHomeomorph Circle ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    z.val ∈ fullPlaneArcPatch e ↔ z ∈ diskArcPatch e := by
  constructor
  · rintro ⟨w,hw,hwz⟩
    have hz : z.val ≠ 0 := hwz ▸ w.property
    refine ⟨⟨z,hz⟩,?_,rfl⟩
    change ((homeomorphUnitSphereProd ℂ) ⟨z.val,hz⟩).1 ∈ e.source
    have heq : w = (⟨z.val,hz⟩ : ({0}ᶜ : Set ℂ)) := Subtype.ext hwz
    exact heq ▸ hw
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w.val.val,w.property⟩,hw,rfl⟩

/-- The ambient angular/radial coordinate restricts to the exact
coordinate on the original closed-disk cap sector. -/
theorem fullPlaneArcHalfplaneHomeomorph_on_disk
    (e : OpenPartialHomeomorph Circle ℝ) (z : diskArcPatch e) :
    (fullPlaneArcHalfplaneHomeomorph e
      ⟨z.val.val,(mem_fullPlaneArcPatch_iff_diskArcPatch e z.val).mpr z.property⟩).val =
      (diskArcHalfStripHomeomorph e z).val := by
  apply Complex.ext
  · rw [fullPlaneArcHalfplaneHomeomorph_re,diskArcHalfStripHomeomorph_re]
  · let hf := (IsEmbedding.subtypeVal :
      IsEmbedding (Subtype.val : (({0}ᶜ : Set ℂ)) → ℂ)
      ).homeomorphImage (fullPlaneArcRadialSource e)
    let hd := (IsEmbedding.subtypeVal :
      IsEmbedding (Subtype.val :
        {z : Metric.closedBall (0 : ℂ) 1 | z.val ≠ 0} → Metric.closedBall (0 : ℂ) 1)
      ).homeomorphImage (diskArcRadialSource e)
    let fz : fullPlaneArcPatch e :=
      ⟨z.val.val,(mem_fullPlaneArcPatch_iff_diskArcPatch e z.val).mpr z.property⟩
    let a := hf.symm fz
    let b := hd.symm z
    have ha : a.val.val = z.val.val := congrArg Subtype.val (hf.apply_symm_apply fz)
    have hb : b.val.val = z.val := congrArg Subtype.val (hd.apply_symm_apply z)
    change e ((homeomorphUnitSphereProd ℂ) a.val).1 =
      e (closedUnitDiskRadialHomeomorph b.val).1
    change e ((homeomorphUnitSphereProd ℂ) a.val).1 =
      e ((homeomorphUnitSphereProd ℂ) ⟨b.val.val.val,b.val.property⟩).1
    have hab : a.val = (⟨b.val.val.val,b.val.property⟩ : ({0}ᶜ : Set ℂ)) :=
      Subtype.ext (ha.trans (congrArg Subtype.val hb).symm)
    rw [hab]

/-- An ambient partial chart extending the cap coordinate over a chosen
boundary point, with exact source, target and disk-side values. -/
theorem exists_fullPlaneArc_chart
    (e : OpenPartialHomeomorph Circle ℝ) (p : Circle) (hp : p ∈ e.source) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ,
      c.source = fullPlaneArcPatch e ∧
      c.target = {z : ℂ | -1 < z.re ∧ z.im ∈ e.target} ∧
      ∀ z : diskArcPatch e, c z.val.val = (diskArcHalfStripHomeomorph e z).val := by
  have hpfull : (p : ℂ) ∈ fullPlaneArcPatch e :=
    (mem_fullPlaneArcPatch_iff_diskArcPatch e (unitDiskBoundaryPoint p)).mpr
      ((boundary_mem_diskArcPatch_iff e p).mpr hp)
  have ht : IsOpen {z : ℂ | -1 < z.re ∧ z.im ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (e.open_target.preimage Complex.continuous_im)
  obtain ⟨c,hcs,hct,hcval⟩ := exists_partial_chart_with_exact_regions
    (fullPlaneArcPatch e) (isOpen_fullPlaneArcPatch e)
    {z : ℂ | -1 < z.re ∧ z.im ∈ e.target} ht
    (fullPlaneArcHalfplaneHomeomorph e) ⟨p,hpfull⟩
  refine ⟨c,hcs,hct,?_⟩
  intro z
  rw [hcval ⟨z.val.val,(mem_fullPlaneArcPatch_iff_diskArcPatch e z.val).mpr z.property⟩]
  exact fullPlaneArcHalfplaneHomeomorph_on_disk e z

end MCWDClassification
#print axioms MCWDClassification.mem_fullPlaneArcPatch_iff_diskArcPatch
#print axioms MCWDClassification.fullPlaneArcHalfplaneHomeomorph_on_disk
#print axioms MCWDClassification.exists_fullPlaneArc_chart
