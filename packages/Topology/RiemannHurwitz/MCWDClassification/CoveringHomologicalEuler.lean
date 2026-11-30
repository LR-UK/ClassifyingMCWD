module
public import MCWDClassification.CoveringFaceEuler
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex
open DifferentialGeometry.Homology

/-- Euler multiplicativity for a genuine finite-sheeted covering of a
finite geometric complex. The homology finiteness and Euler formula are
proved for the actual total space, not an auxiliary realization. -/
theorem finite_covering_euler_characteristic
    (k : Type) [Field k] {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (p : X → K.space)
    (hp : IsCoveringMap p) (hfin : ∀ y : K.space, (p ⁻¹' {y}).Finite)
    (d : ℕ) (hdegree : ∀ y : K.space, Nat.card {x : X // p x = y} = d) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) = (d : ℤ) * eulerChar k (TopCat.of K.space) := by
  let : Finite (coveringVertex K p) := coveringVertex.finite K hfin
  let : Finite (coveringComplex K p).faces := (coveringComplex_faces_finite K p).to_subtype
  let e : (coveringComplex K p).space ≃ₜ X := coveringSpaceHomeomorph K p hp
  refine ⟨(finiteHomologyType_iff_of_homeomorph k
    (X := TopCat.of (coveringComplex K p).space) (Y := TopCat.of X) e).mp
    (finiteHomologyType_geometricSpace (coveringComplex K p) k), ?_⟩
  calc
    eulerChar k (TopCat.of X) = eulerChar k (TopCat.of (coveringComplex K p).space) :=
      (eulerChar_eq_of_homeomorph k e).symm
    _ = faceEulerChar (coveringComplex K p).toPreAbstractSimplicialComplex :=
      eulerChar_geometricSpace_eq_faceEulerChar (coveringComplex K p) k
    _ = (d : ℤ) * faceEulerChar K.toPreAbstractSimplicialComplex :=
      covering_complex_faceEulerChar hp d hdegree
    _ = (d : ℤ) * eulerChar k (TopCat.of K.space) := by
      rw [eulerChar_geometricSpace_eq_faceEulerChar K k]

end MCWDClassification
