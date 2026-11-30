module
public import MCWDClassification.Section5HarmonicBoundaryIdentification
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory WanderingDynamics.Paper Topology
open scoped Topology Real ENNReal
noncomputable section
namespace MCWDClassification
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Integrable circle boundary data are almost-everywhere strongly measurable
for the actual angular harmonic measure, even if their chosen representative
is not globally Borel. The half-open angular fundamental domain is a
measurable embedding, so no representative measurability is postulated. -/
theorem circleIntegrable_aestronglyMeasurable_angular (φ : ℂ → ℝ)
    (hφ : CircleIntegrable φ 0 1) :
    AEStronglyMeasurable φ unitDiscAngularHarmonicMeasure := by
  let I := Ioc (0 : ℝ) (0 + 2 * π)
  let μI : Measure I := Measure.comap Subtype.val volume
  let E := AddCircle.measurableEquivIoc (2 * π) 0
  let j : I → ℂ := angularCircleMap ∘ E.symm
  have hj : MeasurableEmbedding j := measurableEmbedding_angularCircleMap.comp E.symm.measurableEmbedding
  have hjθ (θ : I) : j θ = circleMap 0 1 (θ : ℝ) := by
    exact angularCircleMap_coe_eq_circleMap θ
  have hmap : Measure.map j μI = Measure.map (circleMap 0 1)
      (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    have heq : j = circleMap 0 1 ∘ (Subtype.val : I → ℝ) := funext hjθ
    rw [heq, ← Measure.map_map (continuous_circleMap 0 1).measurable measurable_subtype_coe,
      map_comap_subtype_coe measurableSet_Ioc]
    simp only [zero_add]
  have hangle : AEStronglyMeasurable (fun θ : ℝ => φ (circleMap 0 1 θ))
      (volume.restrict (Ioc (0 : ℝ) (0 + 2 * π))) := by
    simpa only [zero_add] using hφ.1.aestronglyMeasurable
  have hI : AEStronglyMeasurable ((fun θ : ℝ => φ (circleMap 0 1 θ)) ∘ Subtype.val) μI := by
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioc).aestronglyMeasurable_map_iff.mp
    rw [map_comap_subtype_coe measurableSet_Ioc]
    exact hangle
  have hcomp : AEStronglyMeasurable (φ ∘ j) μI := by
    have heq : φ ∘ j = (fun θ : ℝ => φ (circleMap 0 1 θ)) ∘ (Subtype.val : I → ℝ) := by
      funext θ
      exact congrArg φ (hjθ θ)
    rw [heq]
    exact hI
  have hpush := hj.aestronglyMeasurable_map_iff.mpr hcomp
  rw [hmap] at hpush
  rw [angularHarmonicMeasure_eq_map_interval]
  exact hpush.smul_measure _

/-- The unnormalised angular integral is the scalar multiple of the actual
probability measure already in use. -/
theorem angular_map_interval_eq_smul :
    Measure.map (circleMap 0 1) (volume.restrict (Ioc (0 : ℝ) (2 * π))) =
      ENNReal.ofReal (2 * π) • unitDiscAngularHarmonicMeasure := by
  rw [angularHarmonicMeasure_eq_map_interval, smul_smul,
    ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]

/-- The circle-average integration formula holds for almost-everywhere
measurable representatives, not only globally measurable boundary functions. -/
theorem integral_angularHarmonicMeasure_eq_circleAverage_ae (φ : ℂ → ℝ)
    (hφ : AEStronglyMeasurable φ unitDiscAngularHarmonicMeasure) :
    (∫ ζ, φ ζ ∂unitDiscAngularHarmonicMeasure) = Real.circleAverage φ 0 1 := by
  have hm : AEStronglyMeasurable φ (Measure.map (circleMap 0 1)
      (volume.restrict (Ioc (0 : ℝ) (2 * π)))) := by
    rw [angular_map_interval_eq_smul]
    exact hφ.smul_measure _
  rw [angularHarmonicMeasure_eq_map_interval, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    integral_map (continuous_circleMap 0 1).measurable.aemeasurable hm]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rfl

/-- The Poisson integration formula also holds for actual almost-everywhere
boundary representatives. This is needed to prove, rather than assume, the
null-measurability of the intrinsic end events in Theorem5.5. -/
theorem integral_discPoissonHarmonicMeasure_of_aestronglyMeasurable
    (z : AreaDeficit.Surfaces.unitDisc) (φ : ℂ → ℝ)
    (hφ : AEStronglyMeasurable φ unitDiscAngularHarmonicMeasure) :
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
      integral_angularHarmonicMeasure_eq_circleAverage_ae _
        ((measurable_discPoissonKernel z).aestronglyMeasurable.mul hφ)
    _ = TJK.Harmonic.poisson' φ (z : ℂ) := rfl

end MCWDClassification

