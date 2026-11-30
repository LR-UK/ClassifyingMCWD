module
public import MCWDClassification.DiscAutomorphismParameterTopology
public import RiemannDynamics.Sphere.MobiusAction

@[expose] public section
open Set Matrix AreaDeficit.Surfaces
open scoped ComplexConjugate MatrixGroups
noncomputable section
namespace MCWDClassification

/-- A normalized matrix representative, with lower-right entry one.
This choice of representatives is not asserted to be a group homomorphism. -/
def discAutMatrix (e : DiscAut) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(discAutCircle e : ℂ), -(discAutCircle e : ℂ) * (e.val.symm discZero : ℂ);
    -conj (e.val.symm discZero : ℂ), 1]

theorem discAutMatrix_det (e : DiscAut) :
    (discAutMatrix e).det = (discAutCircle e : ℂ) *
      (1 - conj (e.val.symm discZero : ℂ) * (e.val.symm discZero : ℂ)) := by
  simp [discAutMatrix, Matrix.det_fin_two]
  ring

theorem discAutMatrix_det_ne_zero (e : DiscAut) : (discAutMatrix e).det ≠ 0 := by
  rw [discAutMatrix_det]
  apply mul_ne_zero
  · intro h
    have hu := (discAutCircle e).norm_coe
    rw [h, norm_zero] at hu
    norm_num at hu
  · exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_lt_one
      (mem_ball_zero_iff.mp (e.val.symm discZero).property)
      (mem_ball_zero_iff.mp (e.val.symm discZero).property)

/-- The representative is an actual invertible complex matrix. -/
def discAutGL (e : DiscAut) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (discAutMatrix e) (discAutMatrix_det_ne_zero e)

/-- The representative realizes the previously checked disc automorphism formula. -/
theorem discAutMatrix_fractional_formula (e : DiscAut) (z : unitDisc) :
    (discAutMatrix e 0 0 * (z : ℂ) + discAutMatrix e 0 1) /
      (discAutMatrix e 1 0 * (z : ℂ) + discAutMatrix e 1 1) = (e.val z : ℂ) := by
  rw [discAutCircle_spec e z]
  simp [discAutMatrix]
  ring

/-- Agreement with the matrix action already used by RiemannDynamics on the sphere. -/
theorem discAutGL_smul_coe (e : DiscAut) (z : unitDisc) :
    discAutGL e • ((z : ℂ) : OnePoint ℂ) = ((e.val z : ℂ) : OnePoint ℂ) := by
  have hmat : (discAutGL e : Matrix (Fin 2) (Fin 2) ℂ) = discAutMatrix e := rfl
  have hd : discAutMatrix e 1 0 * (z : ℂ) + discAutMatrix e 1 1 ≠ 0 := by
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_lt_one
      (mem_ball_zero_iff.mp z.property)
      (mem_ball_zero_iff.mp (e.val.symm discZero).property)
    simpa [discAutMatrix, sub_eq_add_neg, add_comm] using h
  rw [OnePoint.smul_some_eq_ite, hmat, ite_eq_right hd, discAutMatrix_fractional_formula]

/-- Continuity of the normalized matrix entries in the checked automorphism topology. -/
theorem continuous_discAutMatrix : Continuous discAutMatrix := by
  have hu : Continuous (fun e : DiscAut => (discAutCircle e : ℂ)) :=
    continuous_subtype_val.comp continuous_discAutCircle
  have ha : Continuous (fun e : DiscAut => (e.val.symm discZero : ℂ)) :=
    continuous_subtype_val.comp continuous_discAut_center
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp only [discAutMatrix, Matrix.of_apply] <;> fun_prop

end MCWDClassification
