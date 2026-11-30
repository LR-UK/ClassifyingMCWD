module
public import MCWDClassification.DiscSpecialMatrixLifts

@[expose] public section
open Set AreaDeficit.Surfaces
open scoped MatrixGroups
noncomputable section
namespace MCWDClassification

/-- A matrix lift with trivial disc action is scalar. The fixed-point
polynomial is evaluated at three distinct points of the disc. -/
theorem discMatrixLift_scalar_of_projection_eq_one (p : discMatrixLiftGroup)
    (hp : discMatrixLiftProjection p = 1) :
    ∃ c : ℂ, (discMatrixLiftRepresentation p : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.scalar (Fin 2) c := by
  let A := discMatrixLiftRepresentation p
  have hf (z : unitDisc) : A.fixpointPolynomial.aeval (z : ℂ) = 0 := by
    apply Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.mpr
    have h := discMatrixLift_action p z
    rw [hp] at h
    exact h
  have he (z : ℂ) (hz : ‖z‖ < 1) :
      A 1 0 * z ^ 2 + (A 1 1 - A 0 0) * z - A 0 1 = 0 := by
    have h := hf ⟨z, mem_ball_zero_iff.mpr hz⟩
    simpa [Matrix.GeneralLinearGroup.fixpointPolynomial] using h
  have h0 := he 0 (by norm_num)
  have hp' := he (1 / 2) (by norm_num)
  have hm' := he (-(1 / 2)) (by norm_num)
  have hb : A 0 1 = 0 := by simpa using h0
  have hc : A 1 0 = 0 := by linear_combination 2 * hp' + 2 * hm' + 4 * hb
  have hd : A 1 1 = A 0 0 := by linear_combination hp' - hm'
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar, Matrix.diagonal, hb, hc, hd, A]

/-- Determinant-one lifts of the identity have matrix equal to I or -I.
This identifies the finite scalar ambiguity before transferring discreteness. -/
theorem discSpecialMatrixLift_kernel_matrices (p : discSpecialMatrixLiftGroup)
    (hp : discSpecialMatrixLiftProjection p = 1) :
    (discMatrixLiftRepresentation p.val : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
    (discMatrixLiftRepresentation p.val : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  obtain ⟨c, hc⟩ := discMatrixLift_scalar_of_projection_eq_one p.val hp
  have hd : (discMatrixLiftRepresentation p.val : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    have h := p.property
    change Matrix.GeneralLinearGroup.det (discMatrixLiftRepresentation p.val) = 1 at h
    exact congrArg (fun u : ℂˣ => (u : ℂ)) h
  rw [hc] at hd
  have hs : c ^ 2 = 1 := by simpa using hd
  rcases (sq_eq_one_iff).mp hs with h | h
  · left
    simpa [h] using hc
  · right
    rw [hc, h]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.scalar, Matrix.diagonal]

end MCWDClassification

