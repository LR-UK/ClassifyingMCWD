module
public import MCWDClassification.DiscMatrixLifts
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open Set AreaDeficit.Surfaces
open scoped MatrixGroups
noncomputable section
namespace MCWDClassification

/-- Scalar matrices act trivially on the finite part of the projective line. -/
theorem scalarGL_smul_coe (u : ℂˣ) (z : ℂ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • (z : OnePoint ℂ) = z := by
  rw [OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar, Matrix.diagonal, u.ne_zero]

/-- Scalar multiplication changes the matrix lift but not its disc action. -/
def discScalarLift (u : ℂˣ) : discMatrixLiftGroup :=
  ⟨(Matrix.GeneralLinearGroup.scalar (Fin 2) u, 1), fun z => scalarGL_smul_coe u z⟩

/-- Determinant-one lifts of holomorphic disc automorphisms. -/
def discSpecialMatrixLiftGroup : Subgroup discMatrixLiftGroup :=
  (Matrix.GeneralLinearGroup.det.comp discMatrixLiftRepresentation).ker

/-- The projection of determinant-one lifts to disc automorphisms. -/
def discSpecialMatrixLiftProjection : discSpecialMatrixLiftGroup →* DiscAut :=
  discMatrixLiftProjection.comp discSpecialMatrixLiftGroup.subtype

/-- Every disc automorphism admits a determinant-one matrix lift. This
removes the continuous scalar freedom before the discreteness argument. -/
theorem discSpecialMatrixLiftProjection_surjective :
    Function.Surjective discSpecialMatrixLiftProjection := by
  intro e
  obtain ⟨p, hp⟩ := discMatrixLiftProjection_surjective e
  let d : ℂˣ := Matrix.GeneralLinearGroup.det (discMatrixLiftRepresentation p)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((d : ℂ)⁻¹) (by norm_num : 0 < (2 : ℕ))
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num : 2 ≠ 0)] at hc
    exact (inv_ne_zero d.ne_zero) hc.symm
  let u : ℂˣ := Units.mk0 c hc0
  have hu : u ^ 2 = d⁻¹ := by
    apply Units.ext
    simpa [u] using hc
  let q : discMatrixLiftGroup := discScalarLift u * p
  have hq : q ∈ discSpecialMatrixLiftGroup := by
    change Matrix.GeneralLinearGroup.det (discMatrixLiftRepresentation q) = 1
    change Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u * discMatrixLiftRepresentation p) = 1
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar]
    change u ^ 2 * d = 1
    rw [hu, inv_mul_cancel]
  refine ⟨⟨q, hq⟩, ?_⟩
  change discMatrixLiftProjection (discScalarLift u * p) = e
  rw [map_mul]
  change 1 * discMatrixLiftProjection p = e
  simpa using hp

end MCWDClassification

