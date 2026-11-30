module
public import MCWDClassification.RealAnalyticParameterPartition
public import MCWDClassification.InjectivePartitionAreaAssembly
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification

/-- Exact NONINJECTIVE one-dimensional parameter accounting. The partition,
its image measurability and true source fibre counts are constructed from
the analytic real map; Mathlib's one-sheet Jacobian supplies every local
identity. No partition, Jacobian identity or final target-edge data is a
hypothesis. Arbitrary measurable ENNReal weights are allowed. -/
theorem measurable_fibre_count_and_real_parameter_jacobian
    {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hh : AnalyticOnNhd ℝ h S) (hd : ∀ t ∈ S, deriv h t ≠ 0) :
    Measurable (fun y => ({t ∈ S | h t = y}.encard : ℝ≥0∞)) ∧
      ∀ g : ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ t in S, ENNReal.ofReal |deriv h t| * g (h t)) =
          ∫⁻ y, ({t ∈ S | h t = y}.encard : ℝ≥0∞) * g y := by
  obtain ⟨A, hAm, hAs, hAi, hAd, hAc, hAim⟩ :=
    exists_measurable_real_analytic_parameter_partition hS hh hd
  refine ⟨measurable_fibre_encard_of_injective_partition h S A hAc hAd hAi hAim, ?_⟩
  intro g hg
  exact lintegral_eq_fibre_encard_mul_of_injective_partition
    volume volume h S A hAc hAd hAi hAm hAim
    (fun t => ENNReal.ofReal |deriv h t| * g (h t)) g hg
    (fun n => (MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      (hAm n) (fun t ht => (hh t (hAs n ht)).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (hAi n) g).symm)

end MCWDClassification
