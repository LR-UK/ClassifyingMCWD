module
public import MCWDClassification.External.DifferentialGeometry.Topology.Simplex.AttachmentRelativeHomology
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Algebra.FiniteTypeMap
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Relative

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits Topology
open Convexity.StdSimplex
open DifferentialGeometry.Homology
open DifferentialGeometry.Simplex
open DifferentialGeometry.Simplex.Attachment
noncomputable section
namespace MCWDClassification

/-- A genuine simplex attachment along its full boundary preserves finite
homology type. The pushout is the actual gluing, not a numerical hypothesis. -/
theorem finiteHomologyType_of_simplex_attachment
    (k : Type) [Field k] {I : Type} [Fintype I] [Nonempty I]
    {X P : TopCat} {g : TopCat.of (boundary I) ⟶ X}
    {r : TopCat.of (coordinateSet ℝ I) ⟶ P} {b : X ⟶ P}
    (h : IsPushout boundaryι g r b)
    (hX : finiteHomologyType k X)
    (hS : finiteHomologyType k (TopCat.of (coordinateSet ℝ I)))
    (hB : finiteHomologyType k (TopCat.of (boundary I))) :
    finiteHomologyType k P := by
  let e : X ≃ₜ range b :=
    (DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr h
      isClosedEmbedding_boundaryι).isEmbedding.toHomeomorph
  have hb : finiteHomologyType k (TopCat.of (range b)) :=
    (finiteHomologyType_iff_of_homeomorph k e).mp hX
  let φ := cellRelativeChainMap (ModuleCat.of k k) h
  let : QuasiIso φ := quasiIso_cellRelativeChainMap (ModuleCat.of k k) h
  have hr := (DifferentialGeometry.HomologicalComplex.finiteHomologyType_iff_of_quasiIso
    φ).mp (finiteHomologyType_relativeChainComplex
      (TopCat.of (coordinateSet ℝ I)) (boundary I) k hB hS)
  exact DifferentialGeometry.HomologicalComplex.finiteHomologyType_middle
    (relativeShortComplex P (range b) (ModuleCat.of k k))
    (relativeShortExact P (range b) (ModuleCat.of k k)) hb hr

private theorem attachment_euler_arithmetic (a c d x y : ℤ)
    (hr : a - c = d - x) (he : y = x) : d = y + a - c := by omega

/-- Euler characteristic of the actual pushout attaching a simplex along
its entire boundary, deduced from the existing relative-chain equivalence. -/
theorem eulerChar_simplex_attachment
    (k : Type) [Field k] {I : Type} [Fintype I] [Nonempty I]
    {X P : TopCat} {g : TopCat.of (boundary I) ⟶ X}
    {r : TopCat.of (coordinateSet ℝ I) ⟶ P} {b : X ⟶ P}
    (h : IsPushout boundaryι g r b)
    (hX : finiteHomologyType k X)
    (hS : finiteHomologyType k (TopCat.of (coordinateSet ℝ I)))
    (hB : finiteHomologyType k (TopCat.of (boundary I))) :
    eulerChar k P = eulerChar k X +
      eulerChar k (TopCat.of (coordinateSet ℝ I)) -
      eulerChar k (TopCat.of (boundary I)) := by
  let e : X ≃ₜ range b :=
    (DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr h
      isClosedEmbedding_boundaryι).isEmbedding.toHomeomorph
  have hb : finiteHomologyType k (TopCat.of (range b)) :=
    (finiteHomologyType_iff_of_homeomorph k e).mp hX
  have hP := finiteHomologyType_of_simplex_attachment k h hX hS hB
  let φ := cellRelativeChainMap (ModuleCat.of k k) h
  let : QuasiIso φ := quasiIso_cellRelativeChainMap (ModuleCat.of k k) h
  have hr := DifferentialGeometry.HomologicalComplex.homologyEulerChar_eq_of_quasiIso φ
  change relativeEulerChar (TopCat.of (coordinateSet ℝ I)) (boundary I) k =
    relativeEulerChar P (range b) k at hr
  have hleft := relativeEulerChar_eq_sub
    (TopCat.of (coordinateSet ℝ I)) (boundary I) k hB hS
  have hright := relativeEulerChar_eq_sub P (range b) k hb hP
  have hdifference := hleft.symm.trans (hr.trans hright)
  have he := eulerChar_eq_of_homeomorph k (X := X) (Y := TopCat.of (range b)) e
  exact attachment_euler_arithmetic _ _ _ _ _ hdifference he

#print axioms finiteHomologyType_of_simplex_attachment
#print axioms eulerChar_simplex_attachment
end MCWDClassification
