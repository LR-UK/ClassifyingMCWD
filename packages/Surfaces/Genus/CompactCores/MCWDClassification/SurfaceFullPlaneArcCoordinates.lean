module
public import MCWDClassification.SurfaceDiskHalfStripCoordinates
public import MCWDClassification.SurfaceExactOpenRegionCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The angular sector in the full punctured plane, using the same
Mathlib radial coordinates as the prescribed cap disk. -/
def fullPlaneArcRadialSource (e : OpenPartialHomeomorph Circle ℝ) :
    Set (({0}ᶜ : Set ℂ)) :=
  {z | ((homeomorphUnitSphereProd ℂ) z).1 ∈ e.source}

/-- The actual ambient open sector extending the closed-disk sector. -/
def fullPlaneArcPatch (e : OpenPartialHomeomorph Circle ℝ) : Set ℂ :=
  Subtype.val '' fullPlaneArcRadialSource e

/-- The full angular sector is open in the ambient complex plane. -/
theorem isOpen_fullPlaneArcPatch (e : OpenPartialHomeomorph Circle ℝ) :
    IsOpen (fullPlaneArcPatch e) := by
  apply isOpen_compl_singleton.isOpenMap_subtype_val
  exact e.open_source.preimage
    (continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous)

/-- Circle-chart angle and unrestricted positive radius on the actual
ambient sector. No extension of a chart on the surface is assumed. -/
def fullPlaneArcPatchHomeomorph (e : OpenPartialHomeomorph Circle ℝ) :
    fullPlaneArcPatch e ≃ₜ e.target × Ioi (0 : ℝ) := by
  let hrad := (homeomorphUnitSphereProd ℂ).subtype
    (p := fun z => z ∈ fullPlaneArcRadialSource e)
    (q := fun p => p.1 ∈ e.source) (fun _ => Iff.rfl)
  let hsplit : {p : Circle × Ioi (0 : ℝ) | p.1 ∈ e.source} ≃ₜ
      e.source × Ioi (0 : ℝ) := {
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
    IsEmbedding (Subtype.val : (({0}ᶜ : Set ℂ)) → ℂ)
    ).homeomorphImage (fullPlaneArcRadialSource e)
  exact himage.symm.trans (hrad.trans
    (hsplit.trans (e.toHomeomorphSourceTarget.prodCongr (Homeomorph.refl _))))

/-- The unrestricted radial coordinate is the ordinary norm. -/
theorem fullPlaneArcPatchHomeomorph_radius
    (e : OpenPartialHomeomorph Circle ℝ) (z : fullPlaneArcPatch e) :
    (fullPlaneArcPatchHomeomorph e z).2.val = ‖z.val‖ := by
  let hz := (IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : (({0}ᶜ : Set ℂ)) → ℂ)
    ).homeomorphImage (fullPlaneArcRadialSource e)
  let a := hz.symm z
  have ha : a.val.val = z.val := hz.apply_symm_apply z |> congrArg Subtype.val
  change ((homeomorphUnitSphereProd ℂ) a.val).2.val = ‖z.val‖
  change ‖a.val.val‖ / 1 = ‖z.val‖
  rw [div_one,ha]

/-- Angle and positive radius give a full open half-strip, extending the
half-strip coordinates on the cap's closed unit disk. -/
def angularRadiusHalfplaneHomeomorph (I : Set ℝ) :
    I × Ioi (0 : ℝ) ≃ₜ {z : ℂ | -1 < z.re ∧ z.im ∈ I} where
  toFun p := ⟨⟨p.2.val - 1,p.1.val⟩,by
    change -1 < p.2.val - 1 ∧ p.1.val ∈ I
    refine ⟨?_,p.1.property⟩
    have hp : 0 < p.2.val := p.2.property
    linarith⟩
  invFun z := (⟨z.val.im,z.property.2⟩,
    ⟨z.val.re + 1,by
      change 0 < z.val.re + 1
      linarith [z.property.1]⟩)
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
    have hc : Continuous (fun p : I × Ioi (0 : ℝ) =>
        (p.2.val - 1,p.1.val)) := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp hc).subtype_mk _
  continuous_invFun := by fun_prop

/-- The actual ambient angular sector in complex half-strip coordinates. -/
def fullPlaneArcHalfplaneHomeomorph (e : OpenPartialHomeomorph Circle ℝ) :
    fullPlaneArcPatch e ≃ₜ {z : ℂ | -1 < z.re ∧ z.im ∈ e.target} :=
  (fullPlaneArcPatchHomeomorph e).trans (angularRadiusHalfplaneHomeomorph e.target)

/-- Its normal coordinate extends the same norm-minus-one coordinate. -/
theorem fullPlaneArcHalfplaneHomeomorph_re
    (e : OpenPartialHomeomorph Circle ℝ) (z : fullPlaneArcPatch e) :
    (fullPlaneArcHalfplaneHomeomorph e z).val.re = ‖z.val‖ - 1 := by
  change (fullPlaneArcPatchHomeomorph e z).2.val - 1 = ‖z.val‖ - 1
  rw [fullPlaneArcPatchHomeomorph_radius]

end MCWDClassification
#print axioms MCWDClassification.fullPlaneArcRadialSource
#print axioms MCWDClassification.fullPlaneArcPatch
#print axioms MCWDClassification.isOpen_fullPlaneArcPatch
#print axioms MCWDClassification.fullPlaneArcPatchHomeomorph
#print axioms MCWDClassification.fullPlaneArcPatchHomeomorph_radius
#print axioms MCWDClassification.angularRadiusHalfplaneHomeomorph
#print axioms MCWDClassification.fullPlaneArcHalfplaneHomeomorph
#print axioms MCWDClassification.fullPlaneArcHalfplaneHomeomorph_re
