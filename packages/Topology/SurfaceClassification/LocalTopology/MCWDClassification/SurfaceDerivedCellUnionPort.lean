module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original DerivedNeighborhoodCells declarations; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Selected statements and proof bodies unchanged. -/
public import MCWDClassification.SurfaceDerivedNeighborhoodCellsPort
public import MCWDClassification.SurfaceFlagBottomPort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem mem_derivedNeighborhood_faces_iff_of_flag
    {K L : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}
    (hd : IsFlag (barycentricSubdivision K) d) (hne : d.Nonempty) :
    (d.image fun s => s.centroid ℝ id) ∈ (derivedNeighborhood K L).faces ↔
      ∀ e ∈ d, ∃ s ∈ L.faces, s.centroid ℝ id ∈ e := by
  constructor
  · intro hu
    obtain ⟨d', hd', _, hsub, himage⟩ := (mem_derivedNeighborhood_faces_iff K L).mp hu
    exact hd.eq_of_image_centroid_eq hd' himage ▸ hsub
  · intro hsub
    exact (mem_derivedNeighborhood_faces_iff K L).mpr ⟨d, hd, hne, hsub, rfl⟩

open Classical in
theorem derivedNeighborhoodCell_faces_subset_derivedNeighborhood
    (K L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ K.faces) {s : Finset E}
    (hs : s ∈ L.faces) : (derivedNeighborhoodCell K s).faces ⊆ (derivedNeighborhood K L).faces := by
  classical
  intro u hu
  obtain ⟨d, hd, hne, rfl⟩ := derivedNeighborhoodCell_faces_subset K s hu
  exact (mem_derivedNeighborhood_faces_iff_of_flag hd hne).mpr fun e he =>
    ⟨s, hs, (mem_derivedNeighborhoodCell_faces_iff_of_flag (hL hs) hd hne).mp hu e he⟩

open Classical in
theorem iUnion_derivedNeighborhoodCell_space (K L : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces ⊆ K.faces) :
    (⋃ s ∈ L.faces, (derivedNeighborhoodCell K s).space) = (derivedNeighborhood K L).space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨u, hu, hxu⟩ := (derivedNeighborhoodCell K s).mem_space_iff.mp hxs
    exact (derivedNeighborhood K L).convexHull_subset_space
      (derivedNeighborhoodCell_faces_subset_derivedNeighborhood K L hL hs hu) hxu
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := (derivedNeighborhood K L).mem_space_iff.mp hx
    obtain ⟨d, hd, hne, hmem, rfl⟩ := (mem_derivedNeighborhood_faces_iff K L).mp hu
    obtain ⟨e₀, he₀, hbot⟩ := hd.exists_bot hne
    obtain ⟨s, hs, hse₀⟩ := hmem e₀ he₀
    refine mem_iUnion₂.mpr ⟨s, hs, (derivedNeighborhoodCell K s).convexHull_subset_space ?_ hxu⟩
    exact (mem_derivedNeighborhoodCell_faces_iff_of_flag (hL hs) hd hne).mpr
      fun e he => hbot e he hse₀

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_derivedNeighborhood_faces_iff_of_flag
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell_faces_subset_derivedNeighborhood
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.iUnion_derivedNeighborhoodCell_space
