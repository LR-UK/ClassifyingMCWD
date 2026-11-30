/-
Pinned planar-Euler reuse: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original path: DifferentialGeometry/Topology/Homology/Coproduct.lean. Original authorship and Apache-2.0 licence retained.
Local adaptation: module/public exposure, local import prefix and Lean compatibility.
No mathematical theorem statement is intentionally changed. See audit/references/PlanarEulerPortProvenance_2026-11-07.json.
-/
module
public import MCWDClassification.External.DifferentialGeometry.Topology.Category.TopCat.SingularCoproduct
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialSet.ChainColimits
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.EulerCharacteristic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace DifferentialGeometry.Homology
universe u
variable {ι : Type u} (X : ι → TopCat.{u}) {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def singularChainSigmaCofan : Cofan (fun i => ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj (X i)) :=
  Cofan.mk (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj (TopCat.of (Σ i, X i)))
    (fun i => ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (TopCat.sigmaι X i))


def singularChainSigmaCofanIsColimit : IsColimit (singularChainSigmaCofan X R) :=
  (Cofan.isColimitMapCoconeEquiv ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R)
    _ (DifferentialGeometry.TopCat.singularSigmaCofan X))
    (isColimitOfPreserves _ (DifferentialGeometry.TopCat.singularSigmaCofanIsColimit X))


def singularHomologySigmaCofan (n : ℕ) : Cofan (fun i =>
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (X i))) :=
  Cofan.mk (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of (Σ i, X i)))
    (fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map (TopCat.sigmaι X i))


def singularHomologySigmaCofanIsColimit [Finite ι] (n : ℕ) : IsColimit (singularHomologySigmaCofan X R n) :=
  (Cofan.isColimitMapCoconeEquiv (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n)
    _ (singularChainSigmaCofan X R)) (isColimitOfPreserves _ (singularChainSigmaCofanIsColimit X R))


def singularHomologySigmaIso [Finite ι] (n : ℕ) :
    (∐ fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (X i)) ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of (Σ i, X i)) :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (singularHomologySigmaCofanIsColimit X R n)


@[reassoc (attr := simp)]
theorem singularHomologySigmaIso_ι_hom [Finite ι] (n : ℕ) (i : ι) :
    Sigma.ι (fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (X i)) i ≫
      (singularHomologySigmaIso X R n).hom =
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map (TopCat.sigmaι X i) :=
  (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom (singularHomologySigmaCofanIsColimit X R n) ⟨i⟩

end DifferentialGeometry.Homology
