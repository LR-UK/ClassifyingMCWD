module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original SubcomplexComplementLink declarations; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Selected statements and proof bodies unchanged. -/
public import MCWDClassification.SurfaceGeneratedSubcomplexPort
public import MCWDClassification.SurfaceDualCellsPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem not_geometricLink_space_subset_of_mem_subcomplexGeneratedBy_compl
    (K A : Geometry.SimplicialComplex ℝ E) (hA : A.faces ⊆ K.faces) {v : E}
    (hvA : {v} ∈ A.faces) (hv : {v} ∈ (subcomplexGeneratedBy K A.facesᶜ).faces) :
    ¬(SimplicialComplex.geometricLink K {v}).space ⊆
      (SimplicialComplex.geometricLink A {v}).space := by
  classical
  obtain ⟨t, ⟨htK, htA⟩, hvt, _⟩ := hv
  have hvt' : v ∈ t := Finset.singleton_subset_iff.mp hvt
  have hne : (t.erase v).Nonempty := by
    rcases (t.erase v).eq_empty_or_nonempty with he | he
    · have ht : t = {v} := (Finset.erase_eq_empty_iff t v).mp he |>.resolve_left
        (K.nonempty_of_mem_faces htK).ne_empty
      exact (htA (ht.symm ▸ hvA)).elim
    · exact he
  have htL : t.erase v ∈ (SimplicialComplex.geometricLink K {v}).faces :=
    (SimplicialComplex.mem_geometricLink_singleton K v _).mpr
      ⟨hne, Finset.notMem_erase _ _, by rwa [Finset.insert_erase hvt']⟩
  have htL' : t.erase v ∉ (SimplicialComplex.geometricLink A {v}).faces := by
    intro ht
    have hi := (SimplicialComplex.mem_geometricLink_singleton A v _).mp ht |>.2.2
    exact htA (Finset.insert_erase hvt' ▸ hi)
  have hAL : (SimplicialComplex.geometricLink A {v}).faces ⊆
      (SimplicialComplex.geometricLink K {v}).faces := fun _ ht => ⟨ht.1, ht.2.1, hA ht.2.2⟩
  intro hsub
  exact notMem_space_of_notMem_faces hAL htL htL'
    (centroid_mem_openSimplex hne)
    (hsub ((SimplicialComplex.geometricLink K {v}).convexHull_subset_space htL
      ((t.erase v).centroid_mem_convexHull hne)))

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.not_geometricLink_space_subset_of_mem_subcomplexGeneratedBy_compl
