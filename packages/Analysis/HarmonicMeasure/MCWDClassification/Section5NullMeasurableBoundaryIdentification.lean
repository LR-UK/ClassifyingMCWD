module
public import MCWDClassification.Section5CircleBoundaryMeasurability
public import MCWDClassification.Section5DiscFatouAdapters

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory WanderingDynamics.Paper
open scoped Topology Real ENNReal
noncomputable section
namespace MCWDClassification

/-- The characteristic-function integration formula requires only
null-measurability; a measurable envelope agrees almost everywhere. -/
theorem integral_indicator_one_of_nullMeasurableSet
    (μ : Measure ℂ) (S : Set ℂ) (hS : NullMeasurableSet S μ) :
    (∫ ζ, S.indicator (1 : ℂ → ℝ) ζ ∂μ) = (μ S).toReal := by
  have heq := hS.toMeasurable_ae_eq
  calc
    (∫ ζ, S.indicator (1 : ℂ → ℝ) ζ ∂μ) =
        ∫ ζ, (toMeasurable μ S).indicator (1 : ℂ → ℝ) ζ ∂μ :=
      integral_congr_ae (indicator_ae_eq_of_ae_eq_set heq.symm)
    _ = (μ (toMeasurable μ S)).toReal := integral_indicator_one (measurableSet_toMeasurable μ S)
    _ = (μ S).toReal := congrArg ENNReal.toReal (measure_congr heq)

/-- The exact bounded-harmonic/indicator specialization used for Theorem5.5.
Actual radial boundary data prove null-measurability of the boundary event,
and the checked Fatou/Poisson representation proves its harmonic mass.
No measurability or harmonic-measure identity is supplied as a hypothesis. -/
theorem bounded_harmonic_radial_indicator_identification
    (u : ℂ → ℝ) (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ M)
    (S : Set ℂ)
    (hlim : ∀ᵐ θ : ℝ, Tendsto
      (fun r : Ico (0 : ℝ) 1 => u ((r : ℂ) * circleMap 0 1 θ)) radialApproach
      (𝓝 (S.indicator (1 : ℂ → ℝ) (circleMap 0 1 θ)))) :
    NullMeasurableSet S unitDiscAngularHarmonicMeasure ∧
      ∀ z : unitDisc, u (z : ℂ) = (discPoissonHarmonicMeasure z S).toReal := by
  let : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  let : NeBot radialApproach := by rw [radialApproach_eq_atTop]; infer_instance
  obtain ⟨ψ, hψ, hψlim, hrep⟩ := bounded_harmonic_radial_limits_and_poisson u hu M hM hbound
  have heqAngle : ∀ᵐ θ : ℝ, ψ (circleMap 0 1 θ) =
      S.indicator (1 : ℂ → ℝ) (circleMap 0 1 θ) := by
    filter_upwards [hψlim, hlim] with θ hψθ hθ
    exact tendsto_nhds_unique (hψθ.comp tendsto_radius_coe_nhdsLT_one) hθ
  have heq := ae_angularHarmonicMeasure_of_ae_angle_any
    (fun ζ => ψ ζ = S.indicator (1 : ℂ → ℝ) ζ) heqAngle
  have hψAE := circleIntegrable_aestronglyMeasurable_angular ψ hψ
  have hSind := hψAE.congr heq
  have hS : NullMeasurableSet S unitDiscAngularHarmonicMeasure :=
    (aemeasurable_indicator_const_iff (1 : ℝ)).mp hSind.aemeasurable
  refine ⟨hS, ?_⟩
  intro z
  have hAC : discPoissonHarmonicMeasure z ≪ unitDiscAngularHarmonicMeasure :=
    withDensity_absolutelyContinuous _ _
  have hψν : AEStronglyMeasurable ψ (discPoissonHarmonicMeasure z) :=
    AEStronglyMeasurable.mono_ac hAC hψAE
  have heqν := hAC.ae_eq heq
  have hSν : NullMeasurableSet S (discPoissonHarmonicMeasure z) :=
    (aemeasurable_indicator_const_iff (1 : ℝ)).mp (hψν.congr heqν).aemeasurable
  calc
    u (z : ℂ) = TJK.Harmonic.poisson' ψ (z : ℂ) := hrep z z.property
    _ = ∫ ζ, ψ ζ ∂discPoissonHarmonicMeasure z :=
      (integral_discPoissonHarmonicMeasure_of_aestronglyMeasurable z ψ hψAE).symm
    _ = ∫ ζ, S.indicator (1 : ℂ → ℝ) ζ ∂discPoissonHarmonicMeasure z := integral_congr_ae heqν
    _ = (discPoissonHarmonicMeasure z S).toReal :=
      integral_indicator_one_of_nullMeasurableSet _ S hSν

end MCWDClassification
