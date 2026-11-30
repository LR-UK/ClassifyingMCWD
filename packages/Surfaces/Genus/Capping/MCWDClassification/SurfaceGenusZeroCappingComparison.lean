module
public import MCWDClassification.SurfaceFiniteCapDisplacement
public import MCWDClassification.SurfaceGenusZero

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- Filling the finite prescribed discs does not destroy the
separating-circle genus-zero property of their open complement.
The actual disc parametrizations and their verified rim extensions
supply the displacement and charted finite-disc deletion arguments. -/
theorem surfaceGenusZero_of_finite_prescribed_cap_complement
    {S I : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [Finite I]
    (A : I → Set S)
    (hcap : ∀ i, ∃ e : closedBall (0 : ℂ) 1 → S,
      IsClosedEmbedding e ∧ range e = A i ∧ HasPrescribedDiskLocalExtensions e)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hgenus : SurfaceGenusZero ↥((⋃ i, A i)ᶜ)) :
    SurfaceGenusZero S := by
  classical
  intro J hJ hJpre
  obtain ⟨H,hH⟩ :=
    exists_displacement_of_finite_prescribed_caps_from_jordanCurve A hcap hdis J hJ
  let B := fun i => H '' A i
  have hAc : ∀ i, IsClosed (A i) := by
    intro i
    obtain ⟨e,he,hr,_⟩ := hcap i
    rw [← hr]
    exact he.isClosed_range
  have hBc : ∀ i, IsClosed (B i) := fun i => H.isClosedMap (A i) (hAc i)
  have hBdis : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨a,ha,hax⟩ ⟨b,hb,hbx⟩
    exact disjoint_left.mp (hdis hij) ha
      ((H.injective (hax.trans hbx.symm)).symm ▸ hb)
  have hBchart : ∀ i, ∃ η : OpenPartialHomeomorph S ℂ,
      B i ⊆ η.source ∧ IsClosedTopologicalDisc (η '' B i) :=
    fun i => (hH i).2
  have hBJ : ∀ i, B i ⊆ Jᶜ := by
    intro i x hx hJx
    exact disjoint_left.mp (hH i).1 hx hJx
  obtain ⟨j⟩ := TauCeti.isJordanCurve_iff.mp hJ
  let jmap : Circle → S := fun c => (j.symm c).val
  have hjc : Continuous jmap := continuous_subtype_val.comp j.symm.continuous
  have hjrange : range jmap = J := by
    ext y
    constructor
    · rintro ⟨c,rfl⟩
      exact (j.symm c).property
    · intro hy
      refine ⟨j ⟨y,hy⟩,?_⟩
      exact congrArg (fun z : J => z.val) (j.symm_apply_apply ⟨y,hy⟩)
  have hJclosed : IsClosed J := by
    rw [← hjrange]
    exact (isCompact_range hjc).isClosed
  have hdeleted : IsPreconnected (Jᶜ \ ⋃ i, B i) :=
    (isPreconnected_sdiff_finite_charted_closedDiscs Jᶜ hJclosed.isOpen_compl
      hJpre B hBc hBchart hBJ hBdis).2
  let V := (⋃ i, B i)ᶜ
  have himage : H '' (⋃ i, A i)ᶜ = V := by
    dsimp [V,B]
    rw [H.image_compl,Set.image_iUnion]
  have hVgenus : SurfaceGenusZero V :=
    hgenus.of_homeomorph ((H.image (⋃ i, A i)ᶜ).trans (Homeomorph.setCongr himage))
  have hJV : J ⊆ V := by
    intro x hx hxb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxb
    exact hBJ i hi hx
  let C : Set V := (Subtype.val : V → S) ⁻¹' J
  let f : Circle → V := fun c => ⟨jmap c,hJV (j.symm c).property⟩
  have hf : Continuous f := hjc.subtype_mk _
  have hfi : Injective f := by
    intro a b hab
    have hval := congrArg (fun z : V => z.val) hab
    exact j.symm.injective (Subtype.ext hval)
  have hr : range f = C := by
    ext y
    constructor
    · rintro ⟨c,rfl⟩
      exact (j.symm c).property
    · intro hy
      refine ⟨j ⟨y.val,hy⟩,?_⟩
      apply Subtype.ext
      exact congrArg (fun z : J => z.val) (j.symm_apply_apply ⟨y.val,hy⟩)
  let T := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  have hCJ : TauCeti.IsJordanCurve C := TauCeti.isJordanCurve_iff.mpr
    ⟨(Homeomorph.setCongr hr).symm.trans T.symm⟩
  apply hVgenus C hCJ
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have hcomplement : (Subtype.val : V → S) '' Cᶜ = Jᶜ \ ⋃ i, B i := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hxJ,hxB⟩
      exact ⟨⟨x,hxB⟩,hxJ,rfl⟩
  rw [hcomplement]
  exact hdeleted

end MCWDClassification
#print axioms MCWDClassification.surfaceGenusZero_of_finite_prescribed_cap_complement
