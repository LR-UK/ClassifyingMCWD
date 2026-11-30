module
public import MCWDClassification.SingularHomologyExactBaseChange
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology

namespace MCWDClassification

/-- Extending the integral unit module to the rationals gives the rational unit. -/
def rationalIntegerUnitIso :
    (ModuleCat.extendScalars (algebraMap ℤ ℚ)).obj (ModuleCat.of ℤ ℤ) ≅
      ModuleCat.of ℚ ℚ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso

/-- The universe lift in the integral coefficients disappears under rational
extension; it has no mathematical effect on the coefficient module. -/
def rationalIntegralCoefficientIso :
    (ModuleCat.extendScalars (algebraMap ℤ ℚ)).obj integralSingularCoefficients ≅
      ModuleCat.of ℚ ℚ :=
  (ModuleCat.extendScalars (algebraMap ℤ ℚ)).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso ≪≫ rationalIntegerUnitIso

/-- Rational singular homology with the Euler-characteristic library's
coefficient convention is extension of the actual integral homology. -/
def rationalIntegralHomologyIso (X : TopCat.{0}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X) ≅
      (ModuleCat.extendScalars (algebraMap ℤ ℚ)).obj (integralSingularHomology n X) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).mapIso
    rationalIntegralCoefficientIso).app X).symm ≪≫
      rationalSingularHomologyBaseChangeIso integralSingularCoefficients X n

/-- A bijective integer-multiple parametrization identifies the actual
integral homology module with the integral unit module. -/
def integralHomologyUnitIso (X : TopCat.{0}) (n : ℕ)
    (a : integralSingularHomology n X)
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    ModuleCat.of ℤ ℤ ≅ integralSingularHomology n X := by
  let l : ℤ →+ integralSingularHomology n X :=
    { toFun := fun k => k • a
      map_zero' := zero_zsmul a
      map_add' := fun k j => add_zsmul a k j }
  exact ((AddEquiv.ofBijective l ha).toIntLinearEquiv
    (modM := inferInstance) (modM₂ := inferInstance)).toModuleIso

/-- An integral fundamental generator gives rational top homology of dimension
one in the same degree. No alternative homology carrier is introduced. -/
def rationalHomologyUnitIso_of_integral_generator (X : TopCat.{0}) (n : ℕ)
    (a : integralSingularHomology n X)
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X) ≅
      ModuleCat.of ℚ ℚ :=
  rationalIntegralHomologyIso X n ≪≫
    ((ModuleCat.extendScalars (algebraMap ℤ ℚ)).mapIso (integralHomologyUnitIso X n a ha)).symm ≪≫
      rationalIntegerUnitIso

/-- In particular, the rational homology module cannot vanish. -/
theorem rationalHomology_not_isZero_of_integral_generator
    (X : TopCat.{0}) (n : ℕ) (a : integralSingularHomology n X)
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X) := by
  intro hz
  have hq : IsZero (ModuleCat.of ℚ ℚ) :=
    hz.of_iso (rationalHomologyUnitIso_of_integral_generator X n a ha).symm
  let : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero hq
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

end MCWDClassification
#print axioms MCWDClassification.rationalIntegerUnitIso
#print axioms MCWDClassification.rationalIntegralCoefficientIso
#print axioms MCWDClassification.rationalIntegralHomologyIso
#print axioms MCWDClassification.integralHomologyUnitIso
#print axioms MCWDClassification.rationalHomologyUnitIso_of_integral_generator
#print axioms MCWDClassification.rationalHomology_not_isZero_of_integral_generator
