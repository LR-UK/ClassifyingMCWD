module
public import MCWDClassification.SurfaceTriangulation
public import MCWDClassification.CoveringEulerHomeomorph

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology
open DifferentialGeometry.Topology.SimplicialComplex

/-- Finite-sheeted covering Euler multiplicativity on a compact connected
topological surface with boundary. The target triangulation and both
homology finiteness assertions are conclusions, using the pinned
Moise–Radó theorem and the existing covering-complex construction.
No planarity, genus-zero, or Euler formula is an input. -/
theorem finite_covering_euler_compact_bordered_surface
    (k : Type) [Field k] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 Y]
    (p : X → Y) (hp : IsCoveringMap p)
    (hfin : ∀ y : Y, (p ⁻¹' {y}).Finite)
    (d : ℕ) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = d) :
    finiteHomologyType k (TopCat.of Y) ∧
      finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) = (d : ℤ) * eulerChar k (TopCat.of Y) := by
  obtain ⟨V, iV, K, hK, _hdim, ⟨e⟩⟩ :=
    exists_finite_geometric_complex_of_compact_surface Y
  let := iV
  let := hK.fintype
  have hY : finiteHomologyType k (TopCat.of Y) :=
    (finiteHomologyType_iff_of_homeomorph k
      (X := TopCat.of K.space) (Y := TopCat.of Y) e).mp
      (finiteHomologyType_geometricSpace K k)
  obtain ⟨hX, hEuler⟩ :=
    finite_covering_euler_of_base_homeomorph k K e p hp hfin d hdegree
  exact ⟨hY, hX, hEuler⟩

#print axioms finite_covering_euler_compact_bordered_surface
end MCWDClassification
