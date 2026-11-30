module
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
open Function
noncomputable section
namespace MCWDClassification

/-- First directional chain rule for the real scalar factor in the
local relation v = alpha composed with u, source lines 1135–1136. -/
theorem scalar_comp_fderiv_apply (α : ℝ → ℝ) (u : ℂ → ℝ) (z v : ℂ)
    (hα : DifferentiableAt ℝ α (u z)) (hu : DifferentiableAt ℝ u z) :
    fderiv ℝ (α ∘ u) z v = deriv α (u z) * fderiv ℝ u z v := by
  have h := hα.hasDerivAt.comp_hasFDerivAt z hu.hasFDerivAt
  simpa only [smul_apply, smul_eq_mul] using
    congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h.fderiv

/-- The diagonal second directional chain rule. The pointwise first-chain
identity is differentiated using the product rule. Localisation to a regular
coordinate neighbourhood is a separate step in the full uniqueness proof. -/
theorem scalar_comp_second_directional (α : ℝ → ℝ) (u : ℂ → ℝ) (z v : ℂ)
    (hα : Differentiable ℝ α) (hu : Differentiable ℝ u)
    (hα' : DifferentiableAt ℝ (deriv α) (u z))
    (huv : DifferentiableAt ℝ (fun w => fderiv ℝ u w v) z) :
    fderiv ℝ (fun w => fderiv ℝ (α ∘ u) w v) z v =
      deriv (deriv α) (u z) * (fderiv ℝ u z v) ^ 2 +
      deriv α (u z) * fderiv ℝ (fun w => fderiv ℝ u w v) z v := by
  have hfirst : (fun w => fderiv ℝ (α ∘ u) w v) =
      fun w => deriv α (u w) * fderiv ℝ u w v :=
    funext fun w => scalar_comp_fderiv_apply α u w v (hα (u w)) (hu w)
  rw [hfirst]
  have hc := hα'.hasDerivAt.comp_hasFDerivAt z (hu z).hasFDerivAt
  have hp := hc.mul huv.hasFDerivAt
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hp.fderiv
  calc
    _ = deriv α (u z) * fderiv ℝ (fun w => fderiv ℝ u w v) z v +
        fderiv ℝ u z v * (deriv (deriv α) (u z) * fderiv ℝ u z v) := by
      simpa only [add_apply, smul_apply,
        smul_eq_mul, Function.comp_apply, Pi.mul_def, Function.comp_def] using he
    _ = _ := by ring

end MCWDClassification
