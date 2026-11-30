module
public import MCWDClassification.SurfaceRegularLevelMap
public import MCWDClassification.DiscCoverRegularLeafCharts

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- A noncritical holomorphic potential has a regular imaginary part. -/
theorem imaginary_fderiv_ne_zero_of_deriv_ne_zero
    (q : ℂ → ℂ) (a : ℂ) (hq : DifferentiableAt ℂ q a)
    (hd : deriv q a ≠ 0) : fderiv ℝ (fun w => (q w).im) a ≠ 0 := by
  have h := Complex.imCLM.hasFDerivAt.comp a
    (hq.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  intro hz
  change fderiv ℝ (Complex.imCLM ∘ q) a = 0 at hz
  have he := h.fderiv
  rw [hz] at he
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ => L ((deriv q a)⁻¹ * Complex.I)) he
  simp [mul_comm, hd] at hv

/-- Regularity of a holomorphic imaginary coordinate descends to the
surface reading through its universal covering map. -/
theorem disc_cover_coordinate_regular
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (q : ℂ → ℂ) (u : M → ℝ) (a : unitDisc)
    (hq : AnalyticAt ℂ q (a : ℂ)) (hd : deriv q (a : ℂ) ≠ 0)
    (hu : ∀ b : unitDisc, u (p.projection b) = (q (b : ℂ)).im)
    (hh : RiemannDynamics.MHarmonicAt u (p.projection a)) :
    fderiv ℝ (u ∘ (chartAt ℂ (p.projection a)).symm)
      (chartAt ℂ (p.projection a) (p.projection a)) ≠ 0 := by
  let f := discMapExtension p.projection
  let e := chartAt ℂ (p.projection a)
  have hfa : f (a : ℂ) = p.projection a := discMapExtension_coe _ a
  have hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (a : ℂ) :=
    (discMapExtension_mdifferentiableOn p.projection p.holomorphic a a.property).mdifferentiableAt
      (Metric.isOpen_ball.mem_nhds a.property)
  have hea : f (a : ℂ) ∈ e.source := hfa.symm ▸ mem_chart_source ℂ (p.projection a)
  have hg : DifferentiableAt ℂ (e ∘ f) (a : ℂ) :=
    ((mdifferentiable_chart (I := 𝓘(ℂ)) (p.projection a)).mdifferentiableAt hea).comp
      (a : ℂ) hf |>.differentiableAt
  have hv : DifferentiableAt ℝ (u ∘ e.symm) ((e ∘ f) (a : ℂ)) := by
    simpa only [comp_apply, hfa] using hh.1.differentiableAt (by norm_num)
  have hn : ∀ᶠ w in 𝓝 (a : ℂ), f w ∈ e.source :=
    hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hea)
  have hrec : (fun w => (q w).im) =ᶠ[𝓝 (a : ℂ)] (u ∘ e.symm) ∘ (e ∘ f) := by
    filter_upwards [hn, Metric.isOpen_ball.mem_nhds a.property] with w hw hwD
    simp only [comp_apply, e.left_inv hw]
    exact (hu ⟨w, hwD⟩).symm.trans (congrArg u (discMapExtension_coe p.projection ⟨w, hwD⟩).symm)
  have hr := target_regular_of_level_recurrence (e ∘ f) (fun w => (q w).im)
    (u ∘ e.symm) (a : ℂ) hg hv hrec
    (imaginary_fderiv_ne_zero_of_deriv_ne_zero q a hq.differentiableAt hd)
  simpa only [comp_apply, hfa] using hr

end MCWDClassification
