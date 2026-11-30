module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original CurveInclusion; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceSphereInclusionPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eq_of_subset_of_isPLSphere_one {S T : Set E}
    (hS : IsPLSphere 1 S) (hT : IsPLSphere 1 T) (hST : S ⊆ T) : S = T :=
  eq_of_subset_of_isPLSphere hS hT hST

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.eq_of_subset_of_isPLSphere_one
