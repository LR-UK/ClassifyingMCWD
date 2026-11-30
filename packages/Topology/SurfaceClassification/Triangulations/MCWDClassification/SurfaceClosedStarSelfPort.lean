module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original Combinatorial; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.StdSimplexCone

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_closedStar_self (K : Geometry.SimplicialComplex ℝ E) {v : E} (hv : {v} ∈ K.faces) :
    v ∈ closedStar K v :=
  mem_biUnion (x := ({v} : Finset E))
    ⟨hv, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))⟩
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v)))

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_closedStar_self
