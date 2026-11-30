module
/-
The subtype flattening in isJordanCurve_of_isPLSphere_one reuses the
original seven-line construction at lines 23–29 of
DifferentialGeometry/Topology/PiecewiseLinear/NonseparatingPolygonHomologySummand.lean,
qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Copyright (c) 2026 DifferentialGeometry contributors.
Released under Apache 2.0; attribution retained.
-/
public import MCWDClassification.SurfaceAmbientChartGerms
public import MCWDClassification.SurfaceLocalLinkHelpersPort
public import MCWDClassification.SurfaceJordanTriangleAttachment
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- The existing PL one-sphere parametrization is a Jordan-circle
parametrization, using the same triangle-boundary model as the caps. -/
theorem isJordanCurve_of_isPLSphere_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) : TauCeti.IsJordanCurve J := by
  obtain ⟨f,hf⟩ := hJ
  let β : stdSimplexBoundary 2 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 3) :=
    { toFun := fun z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩
      invFun := fun z => ⟨z.1.1,z.1.2,z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk fun z => z.2.1).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact TauCeti.isJordanCurve_iff.mpr
    ⟨(hf.homeomorph.symm.trans β).trans surfaceTriangleBoundaryCircleHomeomorph⟩

/-- A Jordan curve on a surface with complex-coordinate charts has
empty interior. The proof uses the already checked planar invariance of
domain and Mathlib's empty interior of the unit sphere. -/
theorem interior_eq_empty_of_surface_jordanCurve
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace ℂ P]
    (J : Set P) (hJ : TauCeti.IsJordanCurve J) : interior J = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨j⟩ := TauCeti.isJordanCurve_iff.mp hJ
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let q := (chartAt ℂ p).restrOpen (interior J) isOpen_interior
  have hpq : p ∈ q.source := ⟨mem_chart_source ℂ p,hp⟩
  have hqJ : q.source ⊆ J := fun _ hx => interior_subset hx.2
  let U := H '' q.target
  have hU : IsOpen U := H.isOpenMap q.target q.open_target
  let ec := q.toHomeomorphSourceTarget.trans (H.image q.target)
  let cf : U → J := fun v => ⟨(ec.symm v).val,hqJ (ec.symm v).property⟩
  have hcf : Continuous cf :=
    (continuous_subtype_val.comp ec.symm.continuous).subtype_mk _
  have hcfinj : Injective cf := by
    intro v w h
    apply ec.symm.injective
    exact Subtype.ext (congrArg (fun z : J => z.val) h)
  let f : U → ℂ := fun v => (j (cf v) : ℂ)
  have hfc : Continuous f := continuous_subtype_val.comp (j.continuous.comp hcf)
  have hfi : Injective f := by
    intro v w h
    exact hcfinj (j.injective (Subtype.ext h))
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ := {
    atlas := {H.toOpenPartialHomeomorph}
    chartAt := fun _ => H.toOpenPartialHomeomorph
    mem_chart_source := fun _ => mem_univ _
    chart_mem_atlas := fun _ => Set.mem_singleton _ }
  have hfopen : IsOpen (range f) :=
    DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective_real
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) hU f hfc hfi
  have hfsphere : range f ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro z ⟨v,rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (j (cf v)).norm_coe
  have hsmall := interior_maximal hfsphere hfopen
  rw [interior_sphere (0 : ℂ) one_ne_zero] at hsmall
  exact hsmall ⟨ec ⟨p,hpq⟩,rfl⟩

/-- Every nonempty open surface patch contains a point off a Jordan
curve. This supplies the point used for supported disk displacement. -/
theorem exists_mem_open_not_mem_surface_jordanCurve
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace ℂ P]
    (J : Set P) (hJ : TauCeti.IsJordanCurve J)
    (U : Set P) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p ∈ U, p ∉ J := by
  by_contra hn
  have hUJ : U ⊆ J := by
    intro p hp
    by_contra hpJ
    exact hn ⟨p,hp,hpJ⟩
  have hsub : U ⊆ interior J := interior_maximal hUJ hU
  rw [interior_eq_empty_of_surface_jordanCurve J hJ] at hsub
  obtain ⟨p,hp⟩ := hne
  exact hsub hp

end MCWDClassification
#print axioms MCWDClassification.isJordanCurve_of_isPLSphere_one
#print axioms MCWDClassification.interior_eq_empty_of_surface_jordanCurve
#print axioms MCWDClassification.exists_mem_open_not_mem_surface_jordanCurve
