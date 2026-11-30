module
public import MCWDClassification.IntegralOrientationChartComparison
public import MCWDClassification.IntegralOrientationCompatibleAtlas
public import MCWDClassification.ComplexSurfaceChartOrientation
public import MCWDClassification.CanonicalOrientation.Topology.Homology.EuclideanLocalTop

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory DifferentialGeometry.Topology
open scoped Manifold Topology

namespace MCWDClassification

/-- The actual holomorphic atlas gives the same normalized integral
local-homology map in every chart through a point. -/
theorem normalizedIntegralComplexCharts_agree
    {X : Type} [TopologicalSpace X] [T1Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (x y p : X) (hx : p ∈ (chartAt ℂ x).source) (hy : p ∈ (chartAt ℂ y).source) :
    (normalizedIntegralChartIso (Module.finrank ℝ ℂ) (chartAt ℂ x) p hx).hom.hom =
      (normalizedIntegralChartIso (Module.finrank ℝ ℂ) (chartAt ℂ y) p hy).hom.hom := by
  let e := chartAt ℂ x
  let f := chartAt ℂ y
  let g := e.symm.trans f
  have hgp : g (e p) = f p := by
    change f (e.symm (e p)) = f p
    rw [e.left_inv hx]
  have hd : DifferentiableAt ℝ g (e p) :=
    (complex_chart_transition_differentiableAt x y p hx hy).restrictScalars ℝ
  have hd' : DifferentiableAt ℝ g.symm (g (e p)) := by
    rw [hgp]
    exact (complex_chart_transition_differentiableAt y x p hy hx).restrictScalars ℝ
  have h := integral_chart_maps_eq_transition_det_sign e f p hx hy hd hd'
  rw [sign_pos (complex_chart_transition_real_det_pos x y p hx hy),
    SignType.coe_one,one_smul] at h
  exact h

/-- The original Riemann surface has a coherent, locally realized family
of integral generators in degree two. This conclusion is proved using
its holomorphic atlas; it is not assumed for a capped surface. -/
theorem exists_integral_generator_family_on_complex_surface
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {n : ℕ} (hdim : Module.finrank ℝ ℂ = n) :
    ∃ μ : ∀ x : X, integralLocalHomology n x,
      LocallyRealizedIntegralClasses n μ univ ∧
      ∀ x, Bijective (fun k : ℤ => k • μ x) := by
  subst n
  obtain ⟨c,hc⟩ := exists_integralLocalHomology_generator (0 : ℂ)
  have h := exists_integral_generator_family_of_compatible_charts
    (E := ℂ) (X := X) (Module.finrank ℝ ℂ) c hc
    (fun p x hx => normalizedIntegralComplexCharts_agree p x x hx (mem_chart_source ℂ x))
  exact h

end MCWDClassification
#print axioms MCWDClassification.normalizedIntegralComplexCharts_agree
#print axioms MCWDClassification.exists_integral_generator_family_on_complex_surface
