module
public import MCWDClassification.SurfaceRegularLevelMap

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- A noncritical complex derivative preserves regularity of a real scalar
coordinate under pullback, by the chain rule. -/
theorem source_regular_of_noncritical_level_recurrence
    (f : ℂ → ℂ) (u v : ℂ → ℝ) (z : ℂ)
    (hf : DifferentiableAt ℂ f z) (hv : DifferentiableAt ℝ v (f z))
    (hrec : u =ᶠ[𝓝 z] v ∘ f) (hd : deriv f z ≠ 0)
    (hr : fderiv ℝ v (f z) ≠ 0) : fderiv ℝ u z ≠ 0 := by
  intro hz
  apply hr
  have hcomp := (hv.hasFDerivAt.comp z
    (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq hrec
  have he := hcomp.fderiv
  rw [hz] at he
  ext w
  have hw := congrArg (fun L : ℂ →L[ℝ] ℝ => L ((deriv f z)⁻¹ * w)) he
  simpa [mul_comm, mul_left_comm, mul_assoc, hd] using hw.symm

/-- Surface chart form of regular pullback at a noncritical point. -/
theorem surface_regular_pullback_of_noncritical
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (u : M → ℝ) (v : N → ℝ) (hrec : ∀ y, u y = v (f y)) (x : M)
    (hv : RiemannDynamics.MHarmonicAt v (f x))
    (hd : deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (hr : fderiv ℝ (v ∘ (chartAt ℂ (f x)).symm) (chartAt ℂ (f x) (f x)) ≠ 0) :
    fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  have hdiff : DifferentiableAt ℝ (v ∘ (chartAt ℂ (f x)).symm)
      (surfaceMapInCharts f x (chartAt ℂ x x)) := by
    rw [surfaceMapInCharts_at]
    exact hv.1.differentiableAt (by norm_num)
  apply source_regular_of_noncritical_level_recurrence _ _ _ _
    (analyticAt_surfaceMapInCharts f hf x).differentiableAt hdiff
    (surface_level_recurrence_in_charts f hf.continuous u v hrec x) hd
  simpa only [surfaceMapInCharts_at] using hr

end MCWDClassification
