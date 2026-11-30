module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original RelativeDerivedNeighborhood; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex

public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_faces_of_mem_nhdsWithin_space {K L : Geometry.SimplicialComplex ℝ E}
    (hL : L.faces ⊆ K.faces) {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxL : L.space ∈ 𝓝[K.space] x) : s ∈ L.faces := by
  obtain ⟨O, hO, hxO, hOL⟩ := mem_nhdsWithin.mp hxL
  have hxcl := convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hs) hx
  obtain ⟨y, hyO, hys⟩ := mem_closure_iff.mp hxcl O hO hxO
  obtain ⟨t, ht, hyt⟩ := L.mem_space_iff.mp
    (hOL ⟨hyO, K.convexHull_subset_space hs (openSimplex_subset_convexHull s hys)⟩)
  exact L.down_closed ht (face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hL ht) hys hyt)
    (K.nonempty_of_mem_faces hs)

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_faces_of_mem_nhdsWithin_space
