module
public import MCWDClassification.Section5BoundedFatou

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory
open scoped Topology Real
noncomputable section
namespace MCWDClassification

/-- At the centre of the disc the Poisson integral is the circle average. -/
theorem poisson'_at_zero (ψ : ℂ → ℝ) :
    TJK.Harmonic.poisson' ψ 0 = Real.circleAverage ψ 0 1 := by
  apply Real.circleAverage_congr_sphere
  intro ζ hζ
  have hn : ‖ζ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm, abs_one] using hζ
  simp [poissonKernel_def, hn]

/-- A bounded holomorphic function has an integrable complex radial boundary
function. Its real part retains the exact Poisson representation, rather than
merely the existence of pointwise limits. -/
theorem bounded_holomorphic_radial_boundary_and_mean
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∃ ψ : ℂ → ℂ, CircleIntegrable ψ 0 1 ∧
      CircleIntegrable (fun ζ => ‖ψ ζ‖) 0 1 ∧
      (∀ᵐ θ : ℝ, Tendsto (fun r : ℝ => f (r * circleMap 0 1 θ)) (𝓝[<] 1)
        (𝓝 (ψ (circleMap 0 1 θ)))) ∧
      Real.circleAverage (fun ζ => (ψ ζ).re) 0 1 = (f 0).re := by
  have ha := hf.analyticOnNhd isOpen_ball
  obtain ⟨u, hu, hlu, hpu⟩ := bounded_harmonic_radial_limits_and_poisson
    (fun z => (f z).re) (fun z hz => (ha z hz).harmonicAt_re) M hM
    (fun z hz => (Complex.abs_re_le_norm (f z)).trans (hbound z hz))
  obtain ⟨v, hv, hlv, hpv⟩ := bounded_harmonic_radial_limits_and_poisson
    (fun z => (f z).im) (fun z hz => (ha z hz).harmonicAt_im) M hM
    (fun z hz => (Complex.abs_im_le_norm (f z)).trans (hbound z hz))
  let ψ : ℂ → ℂ := fun ζ => (u ζ : ℂ) + (v ζ : ℂ) * Complex.I
  have huc : CircleIntegrable (fun ζ => (u ζ : ℂ)) 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hu.1, Complex.ofRealCLM.integrable_comp hu.2⟩
  have hvc : CircleIntegrable (fun ζ => (v ζ : ℂ)) 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hv.1, Complex.ofRealCLM.integrable_comp hv.2⟩
  have hψ : CircleIntegrable ψ 0 1 := huc.add (hvc.mul_continuousOn continuousOn_const)
  refine ⟨ψ, hψ, hψ.norm, ?_, ?_⟩
  · filter_upwards [hlu, hlv] with θ hθu hθv
    have hR := (Complex.continuous_ofReal.tendsto _).comp hθu
    have hI := ((Complex.continuous_ofReal.tendsto _).comp hθv).mul_const Complex.I
    simpa only [Function.comp_def, Complex.re_add_im] using hR.add hI
  · simpa [ψ, poisson'_at_zero] using (hpu 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1))).symm

/-- Circle averages respect inequalities holding for almost every real angle. -/
theorem circleAverage_mono_ae_angle {u v : ℂ → ℝ}
    (hu : CircleIntegrable u 0 1) (hv : CircleIntegrable v 0 1)
    (hle : ∀ᵐ θ : ℝ, u (circleMap 0 1 θ) ≤ v (circleMap 0 1 θ)) :
    Real.circleAverage u 0 1 ≤ Real.circleAverage v 0 1 := by
  unfold Real.circleAverage
  simp only [smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_ae (by positivity) hu hv hle) (by positivity)

end MCWDClassification
