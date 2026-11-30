module
/- Adapter for the pinned DiskUnion theorem: apply the already checked
two-dimensional ambient-manifold gluing theorem to a triangulation of
the supplied PL disk. This retains the original DiskUnion statement. -/
public import MCWDClassification.SurfaceBallGluingTwoPort
@[expose] public section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem isPLBall_union_of_inter_isPLBall_one_in_ball {B C D : Set E}
    (hB : IsPLBall 2 B) (hC : IsPLBall 2 C) (hD : IsPLBall 2 D)
    (hCB : C ⊆ B) (hDB : D ⊆ B) (hI : IsPLBall 1 (C ∩ D)) : IsPLBall 2 (C ∪ D) := by
  classical
  obtain ⟨K, hKfin, hKspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hB
  exact hK.isCombinatorialManifoldWithBoundary.isPLBall_union_of_inter_isPLBall_one
    hC hD (hKspace.symm ▸ hCB) (hKspace.symm ▸ hDB) hI
end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_union_of_inter_isPLBall_one_in_ball
