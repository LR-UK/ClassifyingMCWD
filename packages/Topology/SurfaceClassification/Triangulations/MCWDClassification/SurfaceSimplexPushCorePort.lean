module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original SimplexPush; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceConeBaseFlatPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.SimplexAvoiding
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem coneComplex_simplexBoundary_space {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : 2 ≤ T.card) {p : E}
    (hp : p ∈ openSimplex T) :
    (coneComplex (isConeBase_simplexBoundary hT hcard hp)).space = convexHull ℝ (T : Set E) := by
  ext x
  rw [mem_coneComplex_space_iff]
  constructor
  · rintro (hxp | ⟨z, hz, s, hs, hs', rfl⟩)
    · rw [hxp]
      exact openSimplex_subset_convexHull _ hp
    · have hzT : z ∈ convexHull ℝ (T : Set E) :=
        simplexComplex_space_subset T hT
          (space_mono_of_faces_subset (simplexBoundary_faces_subset_simplexComplex T hT) hz)
      rw [add_smul_sub_eq_combo]
      exact (convex_convexHull ℝ _) (openSimplex_subset_convexHull _ hp) hzT
        (by linarith) hs.le (by ring)
  · intro hx
    obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase hT hp hx
    rcases exists_combo_of_mem_convexHull_insert (notMem_erase_of_mem_openSimplex hT hp hv) hxv with
      hxp | ⟨z, hz, s, hs, hs', rfl⟩
    · exact Or.inl hxp
    · exact Or.inr ⟨z, (simplexBoundary T hT).convexHull_subset_space
        (erase_mem_simplexBoundary_faces hT hcard hv) hz, s, hs, hs', rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.coneComplex_simplexBoundary_space
