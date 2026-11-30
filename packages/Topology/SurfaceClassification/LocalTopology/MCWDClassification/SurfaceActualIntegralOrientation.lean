module
public import MCWDClassification.SurfaceActualCapOrientationCoverGeometry
public import MCWDClassification.IntegralComplexSurfaceOrientation
public import MCWDClassification.IntegralOrientationHomeomorph
public import MCWDClassification.IntegralOrientationOpenSubset
public import MCWDClassification.IntegralOrientationDisjointExtension
public import MCWDClassification.SurfaceIntegralFundamentalClassPort

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory DifferentialGeometry.Topology
open scoped Manifold

namespace MCWDClassification

/-- The original holomorphic core and the actual charted disk attachments
supply a coherent local integral generator family on the same finite filling.
No oriented or holomorphic atlas on the caps is an input. -/
theorem exists_integral_generator_family_for_actual_filling
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {P : TopCat} [T2Space P] [ChartedSpace ℂ P]
    {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList)
    {n : ℕ} (hdim : Module.finrank ℝ ℂ = n) :
    ∃ μ : ∀ x : P, integralLocalHomology n x,
      LocallyRealizedIntegralClasses n μ univ ∧
      ∀ x, Bijective (fun k : ℤ => k • μ x) := by
  classical
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace ℂ P
  subst n
  let n := Module.finrank ℝ ℂ
  obtain ⟨D,_hD,⟨e⟩,hU,N,hNo,_hDN,hNd,hcharts,hcoverP⟩ :=
    exists_orientation_cover_geometry_for_actual_filling
      S hS K hcover hJordan hdis hboundary steps
  let U : Set P := (⋃ A ∈ D, A)ᶜ
  let SO : TopologicalSpace.Opens X := ⟨S,hS⟩
  obtain ⟨μS,hμS,hgμS⟩ :=
    exists_integral_generator_family_on_complex_surface (X := SO) rfl
  obtain ⟨μU,hμU,hgμU⟩ :=
    exists_integral_generator_family_homeomorph n e μS hμS hgμS
  let μ := integralOpenSubsetFamily n U hU μU
  have hμ : LocallyRealizedIntegralClasses n μ U :=
    integralOpenSubsetFamily_locally_realized n U hU μU hμU
  have hgμ : ∀ x ∈ U, Bijective (fun k : ℤ => k • μ x) :=
    integralOpenSubsetFamily_is_generator n U hU μU hgμU
  choose q hNq hconn using hcharts
  obtain ⟨c,hc⟩ := exists_integralLocalHomology_generator (0 : ℂ)
  let ν := fun a : D => integralChartFamily n (q a) c
  have hν (a : D) : LocallyRealizedIntegralClasses n (ν a) (N a) :=
    (integralChartFamily_locally_realized n (q a) c).mono_open
      n (ν a) (hNo a) (hNq a)
  have hgν : ∀ (a : D) x, x ∈ N a → Bijective (fun k : ℤ => k • ν a x) :=
    fun a x hx => integralChartFamily_is_generator n (q a) c hc x (hNq a hx)
  obtain ⟨γ,hγ,hgγ,_hγμ⟩ := exists_integral_generator_family_of_disjoint_extensions
    n U N hU hNo hNd hcoverP hconn μ hμ hgμ ν hν hgν
  exact ⟨γ,hγ,hgγ⟩

/-- The same actual compact filling has an integral fundamental generator.
This uses its constructed local orientation family, not a smooth cap atlas. -/
theorem exists_integral_fundamental_generator_for_actual_filling
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {P : TopCat} [T2Space P] [ChartedSpace ℂ P] [CompactSpace P] [ConnectedSpace P]
    {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList) :
    ∃ a : integralSingularHomology 2 P, Bijective (fun k : ℤ => k • a) := by
  obtain ⟨μ,hμ,hgμ⟩ := exists_integral_generator_family_for_actual_filling
    S hS K hcover hJordan hdis hboundary steps Complex.finrank_real_complex
  have hlocal (x : P) : ∃ L : Set P, IsCompact L ∧ x ∈ interior L ∧
      ∃ a : integralRelativeHomology 2 Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap 2 (ContinuousMap.id P)
          (show Lᶜ ⊆ ({y}ᶜ : Set P) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = μ y := by
    obtain ⟨L,hL,hxL,_hLU,a,ha⟩ := hμ x (mem_univ x)
    exact ⟨L,hL,hxL,a,ha⟩
  obtain ⟨a,_ha,_hu,hgen,_hres⟩ :=
    exists_unique_absolute_generator_of_locally_realized_family
      (E := ℂ) 2 (by rw [Complex.finrank_real_complex]) μ hgμ hlocal
  exact ⟨a,hgen⟩

end MCWDClassification
#print axioms MCWDClassification.exists_integral_generator_family_for_actual_filling

#print axioms MCWDClassification.exists_integral_fundamental_generator_for_actual_filling
