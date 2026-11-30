module
public import MCWDClassification.External.WanderingDynamics.CircleAngularMeasure
public import MCWDClassification.Section5ComplexFatouBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory WanderingDynamics.Paper
open scoped Topology Real ENNReal
noncomputable section
namespace MCWDClassification
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The angular parametrization already used by WanderingDynamics is exactly
the ordinary unit-circle parametrization used in the Fatou/end statements. -/
theorem angularCircleMap_coe_eq_circleMap (θ : ℝ) :
    angularCircleMap (θ : AddCircle (2 * π)) = circleMap 0 1 θ := by
  rw [angularCircleMap, fourier_coe_apply]
  simp only [Int.cast_one, mul_one, circleMap, zero_add,
    Complex.ofReal_one, one_mul]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hπ]

/-- The reused angular harmonic measure is normalized Lebesgue angle measure,
with the covering parametrization and the normalization proved explicitly. -/
theorem angularHarmonicMeasure_eq_map_interval :
    unitDiscAngularHarmonicMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ •
        Measure.map (circleMap 0 1) (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
  have hT : ENNReal.ofReal (2 * π) ≠ 0 := by positivity
  have hmp : Measure.map (fun θ : ℝ => (θ : AddCircle (2 * π)))
      (volume.restrict (Ioc (0 : ℝ) (2 * π))) = volume := by
    simpa only [zero_add] using (AddCircle.measurePreserving_mk (T := 2 * π) 0).map_eq
  have hpush : Measure.map angularCircleMap (volume : Measure (AddCircle (2 * π))) =
      Measure.map (circleMap 0 1) (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    calc
      Measure.map angularCircleMap (volume : Measure (AddCircle (2 * π))) =
          Measure.map angularCircleMap (Measure.map (fun θ : ℝ => (θ : AddCircle (2 * π)))
            (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :=
        congrArg (Measure.map angularCircleMap) hmp.symm
      _ = Measure.map (angularCircleMap ∘ (fun θ : ℝ => (θ : AddCircle (2 * π))))
          (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
        Measure.map_map angularCircleMap_continuous.measurable AddCircle.measurable_mk'
      _ = _ := by
        congr 1
        funext θ
        exact angularCircleMap_coe_eq_circleMap θ
  have hscaled : Measure.map angularCircleMap (volume : Measure (AddCircle (2 * π))) =
      ENNReal.ofReal (2 * π) • unitDiscAngularHarmonicMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,
      Measure.map_smul _ angularCircleMap_continuous.measurable.aemeasurable]
    rfl
  calc
    unitDiscAngularHarmonicMeasure = (ENNReal.ofReal (2 * π))⁻¹ •
        (ENNReal.ofReal (2 * π) • unitDiscAngularHarmonicMeasure) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hT ENNReal.ofReal_ne_top, one_smul]
    _ = (ENNReal.ofReal (2 * π))⁻¹ •
        Measure.map angularCircleMap (volume : Measure (AddCircle (2 * π))) := by rw [hscaled]
    _ = _ := congrArg (fun μ => (ENNReal.ofReal (2 * π))⁻¹ • μ) hpush

/-- Lebesgue-a.e. real-angle assertions give angular harmonic-a.e. assertions
for measurable boundary events. -/
theorem ae_angularHarmonicMeasure_of_ae_angle (P : ℂ → Prop)
    (hP : MeasurableSet {ζ | P ζ})
    (h : ∀ᵐ θ : ℝ, P (circleMap 0 1 θ)) :
    ∀ᵐ ζ : ℂ ∂unitDiscAngularHarmonicMeasure, P ζ := by
  rw [angularHarmonicMeasure_eq_map_interval, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  exact (ae_map_iff (continuous_circleMap 0 1).measurable.aemeasurable hP).mpr
    (ae_restrict_of_ae h)

/-- Integrating a measurable real test function against the established
angular harmonic measure agrees with Mathlib's circle average. -/
theorem integral_angularHarmonicMeasure_eq_circleAverage (φ : ℂ → ℝ) (hφ : Measurable φ) :
    (∫ ζ, φ ζ ∂unitDiscAngularHarmonicMeasure) = Real.circleAverage φ 0 1 := by
  rw [angularHarmonicMeasure_eq_map_interval, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    integral_map (continuous_circleMap 0 1).measurable.aemeasurable hφ.aestronglyMeasurable]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rfl

end MCWDClassification
