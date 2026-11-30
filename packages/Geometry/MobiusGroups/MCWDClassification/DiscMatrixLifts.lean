module
public import MCWDClassification.DiscAutomorphismMatrices

@[expose] public section
open Set AreaDeficit.Surfaces
open scoped MatrixGroups
noncomputable section
namespace MCWDClassification

/-- Compatible matrix/disc pairs. Unlike the normalized choice of matrix,
this is a group under the actual matrix and automorphism operations. -/
def discMatrixLiftGroup : Subgroup (GL (Fin 2) ℂ × DiscAut) where
  carrier := {p | ∀ z : unitDisc, p.1 • ((z : ℂ) : OnePoint ℂ) =
    ((p.2.val z : ℂ) : OnePoint ℂ)}
  one_mem' := by intro z; exact one_smul _ _
  mul_mem' := by
    intro p q hp hq z
    change (p.1 * q.1) • ((z : ℂ) : OnePoint ℂ) = _
    rw [mul_smul, hq z, hp (q.2.val z)]
    rfl
  inv_mem' := by
    intro p hp z
    have h := hp (p.2.val.symm z)
    have hi := congrArg (fun x : OnePoint ℂ => p.1⁻¹ • x) h
    simpa using hi.symm

/-- Projection from matrix lifts to the disc automorphism group. -/
def discMatrixLiftProjection : discMatrixLiftGroup →* DiscAut where
  toFun p := p.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The genuine matrix representation of the group of lifts. -/
def discMatrixLiftRepresentation : discMatrixLiftGroup →* GL (Fin 2) ℂ where
  toFun p := p.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every disc automorphism has a matrix lift, by the checked normalized representative. -/
theorem discMatrixLiftProjection_surjective : Function.Surjective discMatrixLiftProjection := by
  intro e
  exact ⟨⟨(discAutGL e, e), discAutGL_smul_coe e⟩, rfl⟩

/-- A lift's matrix action agrees with its projected disc action. -/
theorem discMatrixLift_action (p : discMatrixLiftGroup) (z : unitDisc) :
    discMatrixLiftRepresentation p • ((z : ℂ) : OnePoint ℂ) =
      (((discMatrixLiftProjection p).val z : ℂ) : OnePoint ℂ) := p.property z

/-- Equal matrices in the lift group have equal disc projections. -/
theorem discMatrixLiftProjection_eq_of_matrix_eq (p q : discMatrixLiftGroup)
    (h : discMatrixLiftRepresentation p = discMatrixLiftRepresentation q) :
    discMatrixLiftProjection p = discMatrixLiftProjection q := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  have hz := (discMatrixLift_action p z).symm.trans
    ((congrArg (fun A : GL (Fin 2) ℂ => A • ((z : ℂ) : OnePoint ℂ)) h).trans
      (discMatrixLift_action q z))
  exact OnePoint.coe_injective hz

/-- The matrix representation of the lift group is faithful. -/
theorem discMatrixLiftRepresentation_injective : Function.Injective discMatrixLiftRepresentation := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext h (discMatrixLiftProjection_eq_of_matrix_eq p q h)

/-- Commutation of lift matrices descends to commutation on the disc. -/
theorem discMatrixLiftProjection_commute_of_matrices (p q : discMatrixLiftGroup)
    (hc : Commute (discMatrixLiftRepresentation p) (discMatrixLiftRepresentation q)) :
    Commute (discMatrixLiftProjection p) (discMatrixLiftProjection q) := by
  have h : p * q = q * p := discMatrixLiftRepresentation_injective (by
    simpa only [map_mul] using hc.eq)
  show discMatrixLiftProjection p * discMatrixLiftProjection q =
    discMatrixLiftProjection q * discMatrixLiftProjection p
  simpa only [map_mul] using congrArg discMatrixLiftProjection h

end MCWDClassification
