module
public import MCWDClassification.SurfacePrescribedCapShrink
public import MCWDClassification.SurfaceEmbeddedDiscCompression
public import MCWDClassification.SurfaceJordanCurveEmptyInterior
public import MCWDClassification.SurfaceChartedDiscRemoval

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- Express an embedded closed disc lying in one surface chart as
a closed topological disc in that chart. -/
theorem isClosedTopologicalDisc_chart_image_of_embedding
    {S : Type*} [TopologicalSpace S]
    (e : closedBall (0 : ℂ) 1 → S) (he : Continuous e) (hinj : Injective e)
    (η : OpenPartialHomeomorph S ℂ) (hes : range e ⊆ η.source) :
    IsClosedTopologicalDisc (η '' range e) := by
  let : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : closedBall (0 : ℂ) 1 → ℂ := η ∘ e
  have hf : Continuous f := η.continuousOn.comp_continuous he (fun v => hes ⟨v,rfl⟩)
  have hfi : Injective f := by
    intro v w h
    exact hinj (η.injOn (hes ⟨v,rfl⟩) (hes ⟨w,rfl⟩) h)
  have hr : range f = η '' range e := Set.range_comp η e
  exact ⟨1,zero_lt_one,⟨(hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)⟩⟩

/-- Shrink a prescribed cap using its verified rim extensions, and
compress it inside its own interior chart away from a chosen Jordan
curve. The resulting ambient homeomorphism has compact support in the
specified neighbourhood of the original cap. -/
theorem exists_supported_displacement_of_prescribed_cap_from_jordanCurve
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    (e : closedBall (0 : ℂ) 1 → S) (he : Continuous e) (hinj : Injective e)
    (hLocal : HasPrescribedDiskLocalExtensions e)
    {W : Set S} (hW : IsOpen W) (heW : range e ⊆ W)
    (J : Set S) (hJ : TauCeti.IsJordanCurve J) :
    ∃ H : S ≃ₜ S, Disjoint (H '' range e) J ∧
      (∃ η : OpenPartialHomeomorph S ℂ, H '' range e ⊆ η.source ∧
        IsClosedTopologicalDisc (η '' (H '' range e))) ∧
      ∃ C : Set S, IsCompact C ∧ C ⊆ W ∧ EqOn H id Cᶜ := by
  classical
  let : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcap : IsCompact (range e) := isCompact_range he
  obtain ⟨s,_hs0,hs1,G,_hGc,_hGci,_hG0,⟨C₁,hC₁,hC₁W,hGfix⟩,hGimage⟩ :=
    exists_isotopy_shrink_closedDisk_of_local_extensions e he hinj hLocal hW heW
  obtain ⟨κ,hκ,hκe⟩ :=
    exists_openPartialHomeomorph_ball_of_complex_closedBall_embedding e he hinj
  have ht : κ.target = e '' {v | v.val ∈ ball (0 : ℂ) 1} := by
    ext y
    constructor
    · intro hy
      have hx : κ.symm y ∈ ball (0 : ℂ) 1 := hκ ▸ κ.map_target hy
      refine ⟨⟨κ.symm y,ball_subset_closedBall hx⟩,hx,?_⟩
      rw [← hκe _ hx,κ.right_inv hy]
    · rintro ⟨v,hv,rfl⟩
      rw [← hκe v hv]
      exact κ.map_source (by rwa [hκ])
  have htne : κ.target.Nonempty :=
    ⟨κ 0,κ.map_source (by rw [hκ]; exact mem_ball_self zero_lt_one)⟩
  obtain ⟨p,hpt,hpJ⟩ :=
    exists_mem_open_not_mem_surface_jordanCurve J hJ κ.target κ.open_target htne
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
  have hJcompact : IsCompact J := by
    rw [← hjrange]
    exact isCompact_range hjc
  have hJclosed : IsClosed J := hJcompact.isClosed
  let O := κ.target ∩ Jᶜ
  have hO : IsOpen O := κ.open_target.inter hJclosed.isOpen_compl
  have hK : IsCompact (G 1 '' range e) := hcap.image (G 1).continuous
  have hKt : G 1 '' range e ⊆ e '' {v | v.val ∈ ball (0 : ℂ) 1} := by
    rw [hGimage]
    exact image_mono (fun v hv => mem_ball_zero_iff.mpr (hv.trans_lt hs1))
  obtain ⟨B,hBK,C₂,hC₂,hC₂e,hBfix⟩ :=
    exists_supported_compression_in_embedded_disc_interior e he hinj hK hKt
      hO ⟨p,hpt,hpJ⟩ (fun x hx => ht ▸ hx.1)
  let H := (G 1).trans B
  refine ⟨H,?_,?_,C₁ ∪ C₂,hC₁.union hC₂,union_subset hC₁W (hC₂e.trans heW),?_⟩
  · apply disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ hy
    have hm := hBK ⟨G 1 x,⟨x,hx,rfl⟩,rfl⟩
    exact hm.2 hy
  · have hHt : H '' range e ⊆ κ.target := by
      rintro y ⟨x,hx,rfl⟩
      exact (hBK ⟨G 1 x,⟨x,hx,rfl⟩,rfl⟩).1
    refine ⟨κ.symm,hHt,?_⟩
    have hsur : range (H ∘ e) = H '' range e := Set.range_comp H e
    have hdisc := isClosedTopologicalDisc_chart_image_of_embedding (H ∘ e)
      (H.continuous.comp he) (H.injective.comp hinj) κ.symm
      (by rwa [hsur])
    rwa [hsur] at hdisc
  · intro x hx
    have hx₁ : x ∉ C₁ := fun h => hx (Or.inl h)
    have hx₂ : x ∉ C₂ := fun h => hx (Or.inr h)
    change B (G 1 x) = x
    rw [hGfix 1 hx₁,id_eq,hBfix hx₂]
    rfl

end MCWDClassification
#print axioms MCWDClassification.isClosedTopologicalDisc_chart_image_of_embedding
#print axioms MCWDClassification.exists_supported_displacement_of_prescribed_cap_from_jordanCurve
