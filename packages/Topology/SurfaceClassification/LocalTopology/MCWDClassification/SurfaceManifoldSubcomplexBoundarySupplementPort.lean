module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original ManifoldSubcomplexBoundary; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceManifoldSubcomplexBoundaryPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem inter_closure_sdiff_subset_boundaryComplex {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAK : A.space ⊆ K.space) :
    A.space ∩ closure (K.space \ A.space) ⊆ (boundaryComplex (n + 1) A).space := by
  classical
  obtain ⟨T, hT, hTfin, hTA⟩ := exists_isSubdivision_restrict_isSubdivision K A hAK
  let _ : Finite T.faces := hTfin.to_subtype
  let B := restrict T A.space
  let _ : Finite B.faces := (restrict_faces_finite T A.space).to_subtype
  have h := inter_closure_sdiff_space_subset_boundaryComplex T B (hK.of_isSubdivision hT)
    (hA.of_isSubdivision hTA) (restrict_faces_subset T A.space)
  rw [boundaryComplex_space_of_isSubdivision A B hA hTA,
    show B.space = (restrict T A.space).space from rfl, hTA.space_eq, hT.space_eq] at h
  exact h

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.inter_closure_sdiff_subset_boundaryComplex
