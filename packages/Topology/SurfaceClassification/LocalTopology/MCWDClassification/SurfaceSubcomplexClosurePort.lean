module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original SubcomplexComplement declarations; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Selected statements and proof bodies unchanged. -/
public import MCWDClassification.SurfaceGeneratedSubcomplexPort
public import MCWDClassification.SurfaceDualCellsPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem closure_space_sdiff_space_eq_subcomplexGeneratedBy
    (K A B : Geometry.SimplicialComplex ℝ E) [Finite A.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) :
    closure (A.space \ B.space) = (subcomplexGeneratedBy A B.facesᶜ).space := by
  let R := subcomplexGeneratedBy A B.facesᶜ
  have : Finite R.faces := (subcomplexGeneratedBy_faces_finite A B.facesᶜ).to_subtype
  apply Subset.antisymm
  · apply closure_minimal ?_ (isPolyhedron_space R).isCompact.isClosed
    rintro x ⟨hxA, hxB⟩
    obtain ⟨s, hs, hxs⟩ := A.mem_space_iff.mp hxA
    have hsB : s ∉ B.faces := fun h => hxB (B.convexHull_subset_space h hxs)
    exact R.convexHull_subset_space
      ⟨s, ⟨hs, hsB⟩, Finset.Subset.rfl, A.nonempty_of_mem_faces hs⟩ hxs
  · intro x hx
    obtain ⟨s, ⟨t, ht, hst, -⟩, hxs⟩ := R.mem_space_iff.mp hx
    have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.mpr hst) hxs
    apply closure_mono (s := openSimplex t) ?_
      (convexHull_subset_closure_openSimplex (A.nonempty_of_mem_faces ht.1) hxt)
    intro y hy
    exact ⟨A.convexHull_subset_space ht.1 (openSimplex_subset_convexHull t hy),
      notMem_space_of_notMem_faces hB (hA ht.1) ht.2 hy⟩

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.closure_space_sdiff_space_eq_subcomplexGeneratedBy
