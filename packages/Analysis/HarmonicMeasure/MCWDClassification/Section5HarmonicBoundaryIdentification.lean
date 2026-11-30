module
public import MCWDClassification.Section5AngularMeasureAE

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Real ENNReal
noncomputable section
namespace MCWDClassification

/-- The harmonic mass of a measurable boundary set is the Poisson integral
of its characteristic function, expressed as a real number. -/
theorem discPoissonHarmonicMeasure_toReal_eq_poisson_indicator (z : unitDisc)
    (S : Set ℂ) (hS : MeasurableSet S) :
    (discPoissonHarmonicMeasure z S).toReal =
      TJK.Harmonic.poisson' (S.indicator (1 : ℂ → ℝ)) (z : ℂ) := by
  have h := integral_discPoissonHarmonicMeasure z (S.indicator (1 : ℂ → ℝ))
    (measurable_const.indicator hS)
  rw [integral_indicator_one hS] at h
  exact h

/-- Equal almost-everywhere boundary data give exactly the same Poisson
integral. The equality is measured by the existing real-angle convention. -/
theorem poisson'_congr_ae_angle (φ χ : ℂ → ℝ)
    (h : ∀ᵐ θ : ℝ, φ (circleMap 0 1 θ) = χ (circleMap 0 1 θ)) (z : ℂ) :
    TJK.Harmonic.poisson' φ z = TJK.Harmonic.poisson' χ z := by
  unfold TJK.Harmonic.poisson' Real.circleAverage
  apply congrArg (fun r : ℝ => (2 * π)⁻¹ • r)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h] with θ hθ
  intro _
  exact congrArg (fun r : ℝ => poissonKernel 0 z (circleMap 0 1 θ) * r) hθ

/-- The checked bounded-harmonic Fatou/Poisson theorem identifies a function
with harmonic measure once its radial boundary values are the characteristic
function of a measurable boundary set. No measure identity is assumed. -/
theorem bounded_harmonic_eq_harmonicMeasure_of_radial_indicator
    (u : ℂ → ℝ) (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ M)
    (S : Set ℂ) (hS : MeasurableSet S)
    (hlim : ∀ᵐ θ : ℝ, Tendsto (fun r : ℝ => u (r * circleMap 0 1 θ))
      (𝓝[<] 1) (𝓝 (S.indicator (1 : ℂ → ℝ) (circleMap 0 1 θ))))
    (z : unitDisc) : u (z : ℂ) = (discPoissonHarmonicMeasure z S).toReal := by
  obtain ⟨ψ, _, hψlim, hrep⟩ :=
    bounded_harmonic_radial_limits_and_poisson u hu M hM hbound
  have heq : ∀ᵐ θ : ℝ, ψ (circleMap 0 1 θ) = S.indicator (1 : ℂ → ℝ) (circleMap 0 1 θ) := by
    filter_upwards [hψlim, hlim] with θ hψθ hθ
    exact tendsto_nhds_unique hψθ hθ
  calc
    u (z : ℂ) = TJK.Harmonic.poisson' ψ (z : ℂ) := hrep z z.property
    _ = TJK.Harmonic.poisson' (S.indicator (1 : ℂ → ℝ)) (z : ℂ) :=
      poisson'_congr_ae_angle _ _ heq z
    _ = (discPoissonHarmonicMeasure z S).toReal :=
      (discPoissonHarmonicMeasure_toReal_eq_poisson_indicator z S hS).symm

end MCWDClassification
