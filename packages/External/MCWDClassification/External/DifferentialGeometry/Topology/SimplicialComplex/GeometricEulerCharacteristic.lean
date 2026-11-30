/-
Pinned planar-Euler reuse: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original path: DifferentialGeometry/Topology/SimplicialComplex/GeometricEulerCharacteristic.lean. Original authorship and Apache-2.0 licence retained.
Local adaptation: module/public exposure, local import prefix and Lean compatibility.
No mathematical theorem statement is intentionally changed. See audit/references/PlanarEulerPortProvenance_2026-11-07.json.
-/
module
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.GeometricRealizationHomeomorphism
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.OrderedRealizationEuler
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
  (k : Type u) [Field k]

theorem finiteHomologyType_geometricSpace :
    DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of K.space) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  exact (DifferentialGeometry.Homology.finiteHomologyType_iff_of_homeomorph k
    (Y := TopCat.of K.space) (geometricRealizationHomeomorphism K)).mp
    (finiteHomologyType_orderedRealization K.toPreAbstractSimplicialComplex k)

theorem eulerChar_geometricSpace_eq_faceEulerChar :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of K.space) =
      faceEulerChar K.toPreAbstractSimplicialComplex := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  exact (DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph k
    (Y := TopCat.of K.space) (geometricRealizationHomeomorphism K)).symm.trans
    (eulerChar_orderedRealization_eq_faceEulerChar K.toPreAbstractSimplicialComplex k)

theorem eulerChar_geometricSpace_eq_of_coefficients (l : Type u) [Field l] :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of K.space) =
      DifferentialGeometry.Homology.eulerChar l (TopCat.of K.space) := by
  rw [eulerChar_geometricSpace_eq_faceEulerChar, eulerChar_geometricSpace_eq_faceEulerChar]

end DifferentialGeometry.Topology.SimplicialComplex
