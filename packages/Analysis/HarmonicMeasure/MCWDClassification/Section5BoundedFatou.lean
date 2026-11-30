module
public import MCWDClassification.External.KaczynskiWorks.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Real
noncomputable section
namespace MCWDClassification

/-- Bounded harmonic functions have integrable radial boundary values and
are their Poisson integrals. The genuine Fatou/Poisson theorem is reused
from the pinned KaczynskiWorks port, not postulated as an input. -/
theorem bounded_harmonic_radial_limits_and_poisson
    (u : ℂ → ℝ) (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    (M : ℝ) (_hM : 0 ≤ M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ M) :
    ∃ ψ : ℂ → ℝ, CircleIntegrable ψ 0 1 ∧
      (∀ᵐ θ : ℝ, Tendsto (fun r : ℝ => u (r * circleMap 0 1 θ)) (𝓝[<] 1)
        (𝓝 (ψ (circleMap 0 1 θ)))) ∧
      ∀ z ∈ ball (0 : ℂ) 1, u z = TJK.Harmonic.poisson' ψ z := by
  have hmean : ∃ B : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..2 * π, |u (r * Complex.exp (θ * Complex.I))| ^ (2 : ℝ) ≤ B := by
    refine ⟨(2 * π) * M ^ (2 : ℕ), ?_⟩
    intro r hr
    have hin (θ : ℝ) : (r : ℂ) * circleMap 0 1 θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr.1, norm_circleMap_zero, abs_one, mul_one]
      exact hr.2
    have hcont : Continuous (fun θ : ℝ => u ((r : ℂ) * circleMap 0 1 θ)) :=
      hu.continuousOn.comp_continuous
        (continuous_const.mul (continuous_circleMap 0 1)) hin
    have hle := intervalIntegral.integral_mono
      (by positivity : (0 : ℝ) ≤ 2 * π)
      ((hcont.abs.pow 2).intervalIntegrable 0 (2 * π)) (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => M ^ (2 : ℕ)) volume 0 (2 * π))
      (fun θ => pow_le_pow_left₀ (abs_nonneg _) (hbound _ (hin θ)) 2)
    simpa [Real.rpow_two, circleMap, smul_eq_mul] using hle
  exact TJK.Harmonic.hp_radial_limit_poisson' u hu 2 (by norm_num) hmean

/-- Fatou's radial-limit theorem for an actual bounded holomorphic plane
function on the disc. Almost every real angle is measured using Lebesgue
measure; translating to normalised circle measure is a separate adapter. -/
theorem bounded_holomorphic_radial_limits_ae
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ,
      Tendsto (fun r : ℝ => f (r * circleMap 0 1 θ)) (𝓝[<] 1) (𝓝 w) := by
  have ha := hf.analyticOnNhd isOpen_ball
  have hRe : InnerProductSpace.HarmonicOnNhd (fun z => (f z).re) (ball 0 1) :=
    fun z hz => (ha z hz).harmonicAt_re
  have hIm : InnerProductSpace.HarmonicOnNhd (fun z => (f z).im) (ball 0 1) :=
    fun z hz => (ha z hz).harmonicAt_im
  obtain ⟨ψ, _, hψ, _⟩ := bounded_harmonic_radial_limits_and_poisson
    (fun z => (f z).re) hRe M hM
    (fun z hz => (Complex.abs_re_le_norm (f z)).trans (hbound z hz))
  obtain ⟨χ, _, hχ, _⟩ := bounded_harmonic_radial_limits_and_poisson
    (fun z => (f z).im) hIm M hM
    (fun z hz => (Complex.abs_im_le_norm (f z)).trans (hbound z hz))
  filter_upwards [hψ, hχ] with θ hθRe hθIm
  refine ⟨(ψ (circleMap 0 1 θ) : ℂ) + (χ (circleMap 0 1 θ) : ℂ) * Complex.I, ?_⟩
  have hR := (Complex.continuous_ofReal.tendsto _).comp hθRe
  have hI := ((Complex.continuous_ofReal.tendsto _).comp hθIm).mul_const Complex.I
  simpa only [Function.comp_def, Complex.re_add_im] using hR.add hI

end MCWDClassification