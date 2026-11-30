module
public import MCWDClassification.Section5AngularMeasureAdapters
public import MCWDClassification.Section5DiscFatouAdapters
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory WanderingDynamics.Paper
open scoped Topology Real ENNReal
noncomputable section
namespace MCWDClassification

/-- The classical harmonic measure of the disc viewed from z: the established
normalized angular measure weighted by the Poisson kernel. The angular
measure is supported on the unit circle. -/
def discPoissonHarmonicMeasure (z : unitDisc) : Measure ℂ :=
  unitDiscAngularHarmonicMeasure.withDensity (fun ζ => ENNReal.ofReal (poissonKernel 0 (z : ℂ) ζ))

theorem measurable_discPoissonKernel (z : unitDisc) :
    Measurable (fun ζ : ℂ => poissonKernel 0 (z : ℂ) ζ) := by
  simp only [poissonKernel_def, sub_zero]
  fun_prop

theorem ae_discPoissonKernel_nonneg (z : unitDisc) :
    ∀ᵐ ζ : ℂ ∂unitDiscAngularHarmonicMeasure, 0 ≤ poissonKernel 0 (z : ℂ) ζ := by
  apply ae_angularHarmonicMeasure_of_ae_angle _
    (measurableSet_le measurable_const (measurable_discPoissonKernel z))
  exact Filter.Eventually.of_forall (fun θ => TJK.Harmonic.PoissonAux.kernel_nonneg z.property θ)

theorem integrable_discPoissonKernel (z : unitDisc) :
    Integrable (fun ζ : ℂ => poissonKernel 0 (z : ℂ) ζ) unitDiscAngularHarmonicMeasure := by
  rw [angularHarmonicMeasure_eq_map_interval,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (by positivity))]
  apply (integrable_map_measure (measurable_discPoissonKernel z).aestronglyMeasurable
    (continuous_circleMap 0 1).measurable.aemeasurable).mpr
  exact ((TJK.Harmonic.PoissonAux.continuous_kernel z.property).intervalIntegrable 0 (2 * π)).1

theorem integral_discPoissonKernel (z : unitDisc) :
    (∫ ζ : ℂ, poissonKernel 0 (z : ℂ) ζ ∂unitDiscAngularHarmonicMeasure) = 1 := by
  rw [integral_angularHarmonicMeasure_eq_circleAverage _ (measurable_discPoissonKernel z)]
  exact TJK.Harmonic.PoissonAux.kernel_integral z.property

/-- The Poisson definition has total mass one at every point of the disc. -/
theorem discPoissonHarmonicMeasure_univ (z : unitDisc) :
    discPoissonHarmonicMeasure z univ = 1 := by
  rw [discPoissonHarmonicMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_discPoissonKernel z)
      (ae_discPoissonKernel_nonneg z), integral_discPoissonKernel, ENNReal.ofReal_one]

/-- Integrating boundary data against harmonic measure is exactly the already
checked Poisson integral, with the measure normalization made explicit. -/
theorem integral_discPoissonHarmonicMeasure (z : unitDisc) (φ : ℂ → ℝ) (hφ : Measurable φ) :
    (∫ ζ, φ ζ ∂discPoissonHarmonicMeasure z) = TJK.Harmonic.poisson' φ (z : ℂ) := by
  have hw : Measurable (fun ζ : ℂ => ENNReal.ofReal (poissonKernel 0 (z : ℂ) ζ)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_discPoissonKernel z)
  rw [discPoissonHarmonicMeasure, integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) φ]
  calc
    (∫ ζ : ℂ, (ENNReal.ofReal (poissonKernel 0 (z : ℂ) ζ)).toReal • φ ζ
        ∂unitDiscAngularHarmonicMeasure) =
      ∫ ζ : ℂ, poissonKernel 0 (z : ℂ) ζ * φ ζ ∂unitDiscAngularHarmonicMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_discPoissonKernel_nonneg z] with ζ hζ
        rw [ENNReal.toReal_ofReal hζ, smul_eq_mul]
    _ = Real.circleAverage (fun ζ => poissonKernel 0 (z : ℂ) ζ * φ ζ) 0 1 :=
      integral_angularHarmonicMeasure_eq_circleAverage _ ((measurable_discPoissonKernel z).mul hφ)
    _ = TJK.Harmonic.poisson' φ (z : ℂ) := rfl

end MCWDClassification
