module
/-
The interior-chart construction is adapted from SurfaceDiskMove.lean:17–54,
qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Copyright (c) 2026 DifferentialGeometry contributors.
Released under Apache-2.0; original attribution retained.
The model is ℂ and openness is supplied by the checked planar
invariance-of-domain wrapper, transported by complexPlaneHomeomorph.
-/
public import MCWDClassification.SurfaceAmbientChartGerms
public import MCWDClassification.SurfaceLocalLinkHelpersPort

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- The checked planar invariance-of-domain result, expressed in the
complex-coordinate model used by the actual capped surfaces. -/
theorem isOpen_range_of_continuous_injective_complex_surface
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {U : Set ℂ} (hU : IsOpen U) (f : U → S)
    (hf : Continuous f) (hinj : Injective f) : IsOpen (range f) := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S := {
    atlas := range (fun p : S => (chartAt ℂ p).trans H.toOpenPartialHomeomorph)
    chartAt := fun p => (chartAt ℂ p).trans H.toOpenPartialHomeomorph
    mem_chart_source := fun p => ⟨mem_chart_source ℂ p, mem_univ _⟩
    chart_mem_atlas := fun p => ⟨p,rfl⟩ }
  let V := H '' U
  have hV : IsOpen V := H.isOpenMap U hU
  let c : U ≃ₜ V := H.image U
  let g : V → S := f ∘ c.symm
  have hg : Continuous g := hf.comp c.symm.continuous
  have hgi : Injective g := hinj.comp c.symm.injective
  have ho := DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective_real
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) hV g hg hgi
  have hr : range g = range f := by
    change range (f ∘ c.symm) = range f
    rw [Set.range_comp, c.symm.surjective.range_eq, image_univ]
  rwa [hr] at ho

/-- Open-image form of planar invariance of domain for a continuous
injection into a surface with complex-coordinate charts. -/
theorem isOpen_image_of_continuousOn_injOn_complex_surface
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {U : Set ℂ} (hU : IsOpen U) (f : ℂ → S)
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  have ho := isOpen_range_of_continuous_injective_complex_surface hU
    (fun z : U => f z) (continuousOn_iff_continuous_domRestrict.mp hf)
    (fun x y h => Subtype.ext (hinj x.property y.property h))
  have hr : range (fun z : U => f z) = f '' U := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  rwa [hr] at ho

/-- The interior of a prescribed embedded closed unit disc is one open
surface chart, retaining the original embedding on every interior point. -/
theorem exists_openPartialHomeomorph_ball_of_complex_closedBall_embedding
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (e : closedBall (0 : ℂ) 1 → S) (he : Continuous e) (hinj : Injective e) :
    ∃ κ : OpenPartialHomeomorph ℂ S, κ.source = ball 0 1 ∧
      ∀ v : closedBall (0 : ℂ) 1, v.val ∈ ball (0 : ℂ) 1 → κ v.val = e v := by
  classical
  let F : ℂ → S := fun x =>
    if hx : x ∈ closedBall (0 : ℂ) 1 then e ⟨x,hx⟩
    else e ⟨0,mem_closedBall_self zero_le_one⟩
  have hFv : ∀ v : closedBall (0 : ℂ) 1, F v.val = e v := fun v => dite_eq_left v.2
  have hFc : ContinuousOn F (ball (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (ball (0 : ℂ) 1).domRestrict F =
        e ∘ (fun x : ball (0 : ℂ) 1 => (⟨x.val,ball_subset_closedBall x.2⟩ :
          closedBall (0 : ℂ) 1)) := by
      funext x
      exact hFv ⟨x.val,ball_subset_closedBall x.2⟩
    rw [h]
    exact he.comp (continuous_subtype_val.subtype_mk _)
  have hFinj : InjOn F (ball (0 : ℂ) 1) := by
    intro x hx y hy hxy
    have h := hinj ((hFv ⟨x,ball_subset_closedBall hx⟩).symm.trans
      (hxy.trans (hFv ⟨y,ball_subset_closedBall hy⟩)))
    exact congrArg (fun w : closedBall (0 : ℂ) 1 => w.val) h
  let e₀ := hFinj.toPartialEquiv F (ball (0 : ℂ) 1)
  have hopen : IsOpenMap ((ball (0 : ℂ) 1).domRestrict F) := by
    intro V hV
    have hV' : IsOpen (Subtype.val '' V) := isOpen_ball.isOpenMap_subtype_val V hV
    have hVb : Subtype.val '' V ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨x,-,rfl⟩
      exact x.2
    have himage : (ball (0 : ℂ) 1).domRestrict F '' V = F '' (Subtype.val '' V) := by
      rw [← image_comp]
      rfl
    rw [himage]
    exact isOpen_image_of_continuousOn_injOn_complex_surface hV' F
      (hFc.mono hVb) (hFinj.mono hVb)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hFc hopen isOpen_ball,
    rfl, fun v _ => hFv v⟩

end MCWDClassification
#print axioms MCWDClassification.isOpen_range_of_continuous_injective_complex_surface
#print axioms MCWDClassification.isOpen_image_of_continuousOn_injOn_complex_surface
#print axioms MCWDClassification.exists_openPartialHomeomorph_ball_of_complex_closedBall_embedding
