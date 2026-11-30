module
public import MCWDClassification.ScalarCompositionSecondDerivative
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith

@[expose] public section
open Function InnerProductSpace Laplacian
noncomputable section
namespace MCWDClassification

/-- Evaluation at a fixed direction commutes with differentiating the
first derivative, under the stated differentiability hypothesis. -/
theorem second_directional_eq_hessian_apply (u : ℂ → ℝ) (z v : ℂ)
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) z) :
    fderiv ℝ (fun w => fderiv ℝ u w v) z v = fderiv ℝ (fderiv ℝ u) z v v := by
  rw [fderiv_clm_apply hdu (differentiableAt_const v)]
  simp

/-- The existing Laplacian agrees with the sum of the two second coordinate
partials; no new Laplacian definition is introduced. -/
theorem laplacian_eq_second_partials (u : ℂ → ℝ) (z : ℂ)
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) z) :
    laplacian u z = fderiv ℝ (fun w => fderiv ℝ u w 1) z 1 +
      fderiv ℝ (fun w => fderiv ℝ u w Complex.I) z Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [second_directional_eq_hessian_apply u z 1 hdu,
    second_directional_eq_hessian_apply u z Complex.I hdu]

/-- The scalar composition Laplacian calculation used at line 1136.
The global differentiability inputs here will be localised when constructing
the regular-point factor; second derivatives are required only at z. -/
theorem laplacian_scalar_comp (α : ℝ → ℝ) (u : ℂ → ℝ) (z : ℂ)
    (hα : Differentiable ℝ α) (hu : Differentiable ℝ u)
    (hα' : DifferentiableAt ℝ (deriv α) (u z))
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) z)
    (hdcomp : DifferentiableAt ℝ (fderiv ℝ (α ∘ u)) z) :
    laplacian (α ∘ u) z =
      deriv (deriv α) (u z) * ((fderiv ℝ u z 1)^2 + (fderiv ℝ u z Complex.I)^2) +
      deriv α (u z) * laplacian u z := by
  rw [laplacian_eq_second_partials (α ∘ u) z hdcomp,
    laplacian_eq_second_partials u z hdu,
    scalar_comp_second_directional α u z 1 hα hu hα'
      (hdu.clm_apply (differentiableAt_const 1)),
    scalar_comp_second_directional α u z Complex.I hα hu hα'
      (hdu.clm_apply (differentiableAt_const Complex.I))]
  ring

/-- If both Laplacians vanish and the gradient is nonzero, the scalar
factor has zero second derivative at the attained value, as in line 1136. -/
theorem second_deriv_eq_zero_of_harmonic_composition
    (α : ℝ → ℝ) (u : ℂ → ℝ) (z : ℂ)
    (hα : Differentiable ℝ α) (hu : Differentiable ℝ u)
    (hα' : DifferentiableAt ℝ (deriv α) (u z))
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) z)
    (hdcomp : DifferentiableAt ℝ (fderiv ℝ (α ∘ u)) z)
    (hLu : laplacian u z = 0) (hLc : laplacian (α ∘ u) z = 0)
    (hreg : fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0) :
    deriv (deriv α) (u z) = 0 := by
  have h := laplacian_scalar_comp α u z hα hu hα' hdu hdcomp
  rw [hLu, hLc, mul_zero, add_zero] at h
  have hpos : 0 < (fderiv ℝ u z 1)^2 + (fderiv ℝ u z Complex.I)^2 := by
    rcases hreg with hr | hi
    · nlinarith [sq_pos_of_ne_zero hr, sq_nonneg (fderiv ℝ u z Complex.I)]
    · nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (fderiv ℝ u z 1)]
  exact (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt hpos)

end MCWDClassification
