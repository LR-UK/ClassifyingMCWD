module
public import MCWDClassification.BolschCriticalRadiusValues
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section
open Set Function MeasureTheory
noncomputable section
namespace MCWDClassification

/-- The radial distance of an analytic real parameterisation is genuinely
differentiable away from the origin, by Mathlib's norm derivative theorem. -/
theorem analytic_parameter_radial_distance_differentiableAt
    {α : ℝ → ℂ} {t : ℝ} (hα : AnalyticAt ℝ α t) (hne : α t ≠ 0) :
    DifferentiableAt ℝ (fun s => dist (α s) (0 : ℂ)) t := by
  simpa only [dist_zero_right] using hα.differentiableAt.norm ℝ hne

/-- Mathlib's one-dimensional Sard theorem applied to the ACTUAL radial
distance of an analytic arc parameter. No measurability of T is required. -/
theorem analytic_parameter_radial_critical_values_null
    (α : ℝ → ℂ) (T : Set ℝ) (hα : AnalyticOnNhd ℝ α T) :
    volume ((fun t => dist (α t) (0 : ℂ)) ''
      {t ∈ T | α t ≠ 0 ∧ deriv (fun s => dist (α s) (0 : ℂ)) t = 0}) = 0 := by
  let ψ : ℝ → ℝ := fun t => dist (α t) (0 : ℂ)
  let T₀ : Set ℝ := {t ∈ T | α t ≠ 0}
  have hd (t : ℝ) (ht : t ∈ T₀) :
      HasDerivWithinAt ψ (deriv ψ t) T₀ t :=
    (analytic_parameter_radial_distance_differentiableAt (hα t ht.1) ht.2).hasDerivAt.hasDerivWithinAt
  have hh := bolsch_real_critical_values_null (ψ := ψ) (g := deriv ψ) T₀ hd
  simpa only [T₀,ψ,mem_ofPred_eq,and_assoc] using hh
end MCWDClassification
