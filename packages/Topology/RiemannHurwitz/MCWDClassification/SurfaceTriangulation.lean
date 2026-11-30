module
public import MCWDClassification.BarycentricFiniteComplex
public import MCWDClassification.External.ClassificationOfSurfaces.Triangulation

@[expose] public section
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Moise–Radó triangulation, exposed through Mathlib's actual geometric
complexes. The input is a compact connected Hausdorff topological surface
with boundary, described by ordinary half-space charts. The conclusion
contains finite faces, dimension at most two, and a homeomorphism onto
that same surface. No triangulation or Euler-count hypothesis is assumed.

The existence proof is reused from the pinned ClassificationOfSurfaces
project. `BarycentricFiniteComplex` identifies its barycentric realization
with the concrete Mathlib complex used here. This general surface theorem
still needs to be instantiated on the actual bordered domains in the
Riemann–Hurwitz argument. -/
theorem exists_finite_geometric_complex_of_compact_surface
    (S : Type*) [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)),
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧ Nonempty (K.space ≃ₜ S) := by
  exact exists_finite_mathlib_complex_of_geometricTriangulation
    (Classical.choice (LeanEval.Topology.ClassificationOfSurfaces.moise_triangulation S))

end MCWDClassification
