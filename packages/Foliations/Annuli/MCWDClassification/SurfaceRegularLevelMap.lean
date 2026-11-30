module
public import MCWDClassification.RegularLevelMap
public import MCWDClassification.SurfaceHarmonicPullback

@[expose] public section
open Set Function Filter InnerProductSpace
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- The actual source-to-target chart expression of a surface map. -/
def surfaceMapInCharts (f : M → N) (x : M) : ℂ → ℂ :=
  chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm

omit [IsManifold 𝓘(ℂ) 1 M] [IsManifold 𝓘(ℂ) 1 N] in
@[simp] theorem surfaceMapInCharts_at (f : M → N) (x : M) :
    surfaceMapInCharts f x (chartAt ℂ x x) = chartAt ℂ (f x) (f x) := by
  simp only [surfaceMapInCharts, comp_apply,
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

/-- Holomorphicity of the chart expression on a neighbourhood, not merely
complex differentiability at the single centre point. -/
theorem analyticAt_surfaceMapInCharts (f : M → N)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M) :
    AnalyticAt ℂ (surfaceMapInCharts f x) (chartAt ℂ x x) := by
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc : c x ∈ c.target := c.map_source (mem_chart_source ℂ x)
  let W := c.target ∩ (f ∘ c.symm) ⁻¹' d.source
  have hw : W ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds hc) ?_
    apply (hf.continuous.continuousAt.comp (c.continuousAt_symm hc)).preimage_mem_nhds
    simpa only [comp_apply, c.left_inv (mem_chart_source ℂ x)] using
      d.open_source.mem_nhds (mem_chart_source ℂ (f x))
  have hd : DifferentiableOn ℂ (surfaceMapInCharts f x) W := by
    intro w hw
    have hci := (mdifferentiable_chart (I := 𝓘(ℂ)) x).mdifferentiableAt_symm hw.1
    have hfi := (hf (c.symm w)).comp w hci
    have hdi := (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).mdifferentiableAt hw.2
    exact (hdi.comp w hfi).differentiableAt.differentiableWithinAt
  exact hd.analyticAt hw

omit [IsManifold 𝓘(ℂ) 1 M] [IsManifold 𝓘(ℂ) 1 N] in
/-- The surface recurrence becomes a genuine local equality of the chart
readings used in RiemannDynamics' harmonicity definition. -/
theorem surface_level_recurrence_in_charts (f : M → N)
    (hf : Continuous f) (u : M → ℝ) (v : N → ℝ)
    (hrec : ∀ y, u y = v (f y)) (x : M) :
    u ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
      (v ∘ (chartAt ℂ (f x)).symm) ∘ surfaceMapInCharts f x := by
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc : c x ∈ c.target := c.map_source (mem_chart_source ℂ x)
  have hn : ∀ᶠ w in 𝓝 (c x), f (c.symm w) ∈ d.source := by
    apply (hf.continuousAt.comp (c.continuousAt_symm hc)).preimage_mem_nhds
    simpa only [comp_apply, c.left_inv (mem_chart_source ℂ x)] using
      d.open_source.mem_nhds (mem_chart_source ℂ (f x))
  filter_upwards [hn] with w hw
  change u (c.symm w) = v (d.symm (d (f (c.symm w))))
  rw [d.left_inv hw]
  exact hrec _

/--Source: source/MCWD.pdf.                       
                                                                        
                                           -/
theorem surface_regular_level_recurrence
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (u : M → ℝ) (v : N → ℝ) (hrec : ∀ y, u y = v (f y)) (x : M)
    (hv : RiemannDynamics.MHarmonicAt v (f x))
    (hu : fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 ∧
      fderiv ℝ (v ∘ (chartAt ℂ (f x)).symm) (chartAt ℂ (f x) (f x)) ≠ 0 := by
  have hdiff : DifferentiableAt ℝ (v ∘ (chartAt ℂ (f x)).symm)
      (surfaceMapInCharts f x (chartAt ℂ x x)) := by
    rw [surfaceMapInCharts_at]
    exact hv.1.differentiableAt (by norm_num)
  have hlocal := surface_level_recurrence_in_charts f hf.continuous u v hrec x
  have ha := analyticAt_surfaceMapInCharts f hf x
  refine ⟨deriv_ne_zero_of_regular_level_recurrence _ _ _ _ ha.differentiableAt hdiff hlocal hu, ?_⟩
  simpa only [surfaceMapInCharts_at] using
    target_regular_of_level_recurrence _ _ _ _ ha.differentiableAt hdiff hlocal hu

end MCWDClassification
