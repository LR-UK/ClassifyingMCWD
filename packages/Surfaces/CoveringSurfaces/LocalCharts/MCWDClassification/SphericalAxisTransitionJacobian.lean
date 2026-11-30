module
public import MCWDClassification.SphericalCurveSpeed
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology ENNReal
namespace MCWDClassification

/-- The actual real chain rule DERIVES the factor-two spherical-speed
Jacobian from a local inverse-parameter factorization. No density relation
is assumed; absolute derivative preserves either orientation. -/
theorem spherical_axis_speed_eq_abs_transition_deriv_mul
    {α β : ℝ → ℂ} {h : ℝ → ℝ} {v : ℝ}
    (hβ : DifferentiableAt ℝ β (h v)) (hh : DifferentiableAt ℝ h v)
    (hsame : α =ᶠ[𝓝 v] fun u => β (h u)) :
    ENNReal.ofReal (2 * ‖deriv α v‖ / (1 + ‖α v‖^2)) =
      ENNReal.ofReal |deriv h v| *
        ENNReal.ofReal (2 * ‖deriv β (h v)‖ / (1 + ‖β (h v)‖^2)) := by
  have hc := hβ.hasDerivAt.scomp v hh.hasDerivAt
  have hd : deriv α v = deriv h v • deriv β (h v) := hsame.deriv_eq.trans hc.deriv
  have heq : 2 * ‖deriv α v‖ / (1 + ‖α v‖^2) =
      |deriv h v| * (2 * ‖deriv β (h v)‖ / (1 + ‖β (h v)‖^2)) := by
    rw [hd,norm_smul,Real.norm_eq_abs,hsame.self_of_nhds]
    ring
  rw [heq,ENNReal.ofReal_mul (abs_nonneg _)]

end MCWDClassification
