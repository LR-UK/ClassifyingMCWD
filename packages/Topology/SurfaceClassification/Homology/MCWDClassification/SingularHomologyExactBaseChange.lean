module
public import MCWDClassification.CanonicalOrientation.Topology.Homology.Integral
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology

namespace MCWDClassification

/-- Exact additive functors commute with homology of the same chain complex. -/
def moduleHomologyExactFunctorIso
    {R S : Type} [CommRing R] [CommRing S]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) [F.Additive] [F.PreservesHomology]
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex (.down ℕ)).obj K).homology n ≅ F.obj (K.homology n) :=
  (K.sc n).mapHomologyIso F

/-- Exact coefficient change commuting with coproducts commutes with
actual singular homology. The chain isomorphism is Mathlib's simplicial
extension-of-scalars theorem. -/
def singularHomologyCoefficientFunctorIso
    {R S : Type} [CommRing R] [CommRing S]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) [F.Additive] [F.PreservesHomology]
    [∀ (T : Type), PreservesColimitsOfShape (Discrete T) F]
    (M : ModuleCat.{0} R) (X : TopCat.{0}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} S) n).obj (F.obj M)).obj X) ≅
      F.obj (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj X) := by
  let e := (SSet.chainComplexFunctorObjCompMapIso F M).app (TopCat.toSSet.obj X)
  exact ((HomologicalComplex.homologyFunctor (ModuleCat.{0} S) (.down ℕ) n).mapIso e).symm ≪≫
    moduleHomologyExactFunctorIso F
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).obj X) n

/-- Rational coefficients are a flat extension of the integers. -/
theorem rational_extension_flat : (algebraMap ℤ ℚ).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))

/-- Rational extension of scalars commutes with integral singular homology,
without any manifold or finite-complex assumption. -/
def rationalSingularHomologyBaseChangeIso
    (M : ModuleCat.{0} ℤ) (X : TopCat.{0}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
        ((ModuleCat.extendScalars (algebraMap ℤ ℚ)).obj M)).obj X) ≅
      (ModuleCat.extendScalars (algebraMap ℤ ℚ)).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).obj X) := by
  let F := ModuleCat.extendScalars (algebraMap ℤ ℚ)
  let : PreservesFiniteLimits F :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat rational_extension_flat
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  exact singularHomologyCoefficientFunctorIso F M X n

end MCWDClassification
#print axioms MCWDClassification.moduleHomologyExactFunctorIso
#print axioms MCWDClassification.singularHomologyCoefficientFunctorIso
#print axioms MCWDClassification.rational_extension_flat
#print axioms MCWDClassification.rationalSingularHomologyBaseChangeIso
