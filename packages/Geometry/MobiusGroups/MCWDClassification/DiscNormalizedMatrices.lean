module
public import MCWDClassification.DiscSpecialMatrixLifts
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
open Set Topology AreaDeficit.Surfaces
open scoped MatrixGroups Matrix.Norms.Operator ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- Scalar normalization chosen continuously near the identity. -/
def discMatrixNormalizer (e : DiscAut) : ℂ :=
  (Complex.sqrt (discAutMatrix e).det)⁻¹

theorem discMatrixNormalizer_sq (e : DiscAut) :
    discMatrixNormalizer e ^ 2 = (discAutMatrix e).det⁻¹ := by
  rw [discMatrixNormalizer, inv_pow]
  congr 1
  exact Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)

theorem discMatrixNormalizer_ne_zero (e : DiscAut) : discMatrixNormalizer e ≠ 0 := by
  intro h
  have hs := discMatrixNormalizer_sq e
  rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hs
  exact (inv_ne_zero (discAutMatrix_det_ne_zero e)) hs.symm

theorem discAutMatrix_one : discAutMatrix 1 = 1 := by
  have hz : ((1 : DiscAut).val.symm discZero : ℂ) = 0 := rfl
  have hh : ((1 : DiscAut).val.symm discHalf : ℂ) = 1 / 2 := rfl
  have hu : (discAutCircle 1 : ℂ) = 1 := by
    rw [discAutCircle_formula]
    rw [hz, hh]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [discAutMatrix, hu] <;> rfl

/-- The normalized representative has determinant one. -/
def discNormalizedMatrix (e : DiscAut) : Matrix (Fin 2) (Fin 2) ℂ :=
  discMatrixNormalizer e • discAutMatrix e

theorem discNormalizedMatrix_det (e : DiscAut) : (discNormalizedMatrix e).det = 1 := by
  rw [discNormalizedMatrix, Matrix.det_smul]
  simp only [Fintype.card_fin, discMatrixNormalizer_sq]
  exact inv_mul_cancel₀ (discAutMatrix_det_ne_zero e)

theorem discNormalizedMatrix_one : discNormalizedMatrix 1 = 1 := by
  simp [discNormalizedMatrix, discMatrixNormalizer, discAutMatrix_one]

/-- Continuity is needed only at the identity; no global square-root branch is claimed. -/
theorem continuousAt_discNormalizedMatrix_one : ContinuousAt discNormalizedMatrix 1 := by
  have hd : ContinuousAt (fun e => (discAutMatrix e).det) 1 :=
    (continuous_discAutMatrix.matrix_det).continuousAt
  have hs : ContinuousAt (fun e => Complex.sqrt (discAutMatrix e).det) 1 :=
    (Complex.continuousAt_sqrt (by simp [discAutMatrix_one])).comp hd
  have hi := hs.inv₀ (by simp [discAutMatrix_one])
  exact hi.smul continuous_discAutMatrix.continuousAt

end MCWDClassification



