module
/- Selected original ManifoldRelativeTopology; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceManifoldSubcomplexBoundaryPort
public import MCWDClassification.SurfaceSubcomplexNeighborhoodPort

public import MCWDClassification.SurfaceManifoldSubcomplexBoundarySupplementPort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAK : A.space ⊆ K.space)
    (hdis : Disjoint A.space (boundaryComplex (n + 1) K).space) :
    A.space ∩ closure (K.space \ A.space) = (boundaryComplex (n + 1) A).space := by
  apply Subset.antisymm (inter_closure_sdiff_subset_boundaryComplex K A hK hA hAK)
  intro x hx
  have hxA := boundaryComplex_space_subset (n + 1) A hx
  refine ⟨hxA, ?_⟩
  by_contra hxnot
  have hnhds : A.space ∈ 𝓝[K.space] x := by
    have hO := isClosed_closure.isOpen_compl.mem_nhds hxnot
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyK hyO
    by_contra hyA
    exact hyO (subset_closure ⟨hyK, hyA⟩)
  exact disjoint_left.mp hdis hxA
    ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K A hK hA hAK hxA hnhds).mp hx)

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary
