module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original DerivedNeighborhoodCells declarations, pinned
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0; selected statements and proof bodies unchanged. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodManifold
public import MCWDClassification.SurfaceDualCellsPort
@[expose] public section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def derivedNeighborhoodCell (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    Geometry.SimplicialComplex ℝ E :=
  starComplex (secondDerived K) (s.centroid ℝ id)

open Classical in
theorem derivedNeighborhoodCell_eq_dualCell (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) :
    derivedNeighborhoodCell K s = dualCell (barycentricSubdivision K) {s.centroid ℝ id}
      (singleton_centroid_mem_barycentricSubdivision K hs) :=
  starComplex_barycentricSubdivision_eq_dualCell _ _

open Classical in
theorem mem_derivedNeighborhoodCell_faces_iff_of_flag
    {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {d : Finset (Finset E)} (hd : IsFlag (barycentricSubdivision K) d) (hne : d.Nonempty) :
    (d.image fun e => e.centroid ℝ id) ∈ (derivedNeighborhoodCell K s).faces ↔
      ∀ e ∈ d, s.centroid ℝ id ∈ e := by
  rw [derivedNeighborhoodCell_eq_dualCell K hs, mem_dualCell_faces_iff_of_flag _ hd hne]
  simp only [Finset.singleton_subset_iff]

open Classical in
theorem derivedNeighborhoodCell_faces_subset (K : Geometry.SimplicialComplex ℝ E)
    (s : Finset E) : (derivedNeighborhoodCell K s).faces ⊆ (secondDerived K).faces :=
  starComplex_faces_subset _ _

theorem derivedNeighborhoodCell_faces_finite (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (s : Finset E) : (derivedNeighborhoodCell K s).faces.Finite := by
  classical
  exact (Set.toFinite (secondDerived K).faces).subset
    (derivedNeighborhoodCell_faces_subset K s)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLSphere_or_isPLBall_upperLink
    [FiniteDimensional ℝ E] {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces) {k : ℕ} (hcard : s.card = k + 1) (hk : k ≤ n) :
    IsPLSphere (n - k) (upperLink K s).space ∨ IsPLBall (n - k) (upperLink K s).space := by
  classical
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink K hs
  exact (hK.isPLSphere_or_isPLBall_geometricLink K hs hcard hk).imp
    (fun h => h.of_isPLHomeomorphOn hf.symm) (fun h => h.of_isPLHomeomorphOn hf.symm)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_dualCell
    [FiniteDimensional ℝ E] {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces) {k : ℕ} (hcard : s.card = k + 1) (hk : k ≤ n) :
    IsPLBall (n - k + 1) (dualCell K s hs).space := by
  classical
  let _ : Finite (upperLink K s).faces := (upperLink_faces_finite K s).to_subtype
  rcases hK.isPLSphere_or_isPLBall_upperLink K hs hcard hk with h | h
  · exact (isConeBase_upperLink K hs).isPLBall_of_isPLSphere h
  · exact (isConeBase_upperLink K hs).isPLBall_of_isPLBall h

theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell
    [FiniteDimensional ℝ E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {s : Finset E} (hs : s ∈ K.faces) :
    IsPLBall (n + 1) (derivedNeighborhoodCell K s).space := by
  classical
  rw [derivedNeighborhoodCell_eq_dualCell K hs]
  exact hK.barycentricSubdivision.isPLBall_dualCell _ _
    (k := 0) (Finset.card_singleton _) (Nat.zero_le n)

open Classical in
theorem dualCell_space_inter_eq_dualCell (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ∪ t ∈ K.faces) :
    (dualCell K s hs).space ∩ (dualCell K t ht).space = (dualCell K (s ∪ t) hst).space := by
  classical
  have hfaces := dualCell_faces_inter K hs ht hst
  apply Subset.antisymm
  · rintro x ⟨hxs, hxt⟩
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex (dualCell K s hs) hxs
    have hut := mem_faces_of_mem_openSimplex_of_mem_space (dualCell_faces_subset K ht)
      (dualCell_faces_subset K hs hu) hxu hxt
    have hust : u ∈ (dualCell K (s ∪ t) hst).faces := hfaces ▸ ⟨hu, hut⟩
    exact (dualCell K (s ∪ t) hst).convexHull_subset_space hust
      (openSimplex_subset_convexHull _ hxu)
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := (dualCell K (s ∪ t) hst).mem_space_iff.mp hx
    have hust : u ∈ (dualCell K s hs).faces ∩ (dualCell K t ht).faces := hfaces.symm ▸ hu
    exact ⟨(dualCell K s hs).convexHull_subset_space hust.1 hxu,
      (dualCell K t ht).convexHull_subset_space hust.2 hxu⟩

theorem subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hne : ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space).Nonempty) :
    s ⊆ t ∨ t ⊆ s := by
  classical
  obtain ⟨x, hxs, hxt⟩ := hne
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex (derivedNeighborhoodCell K s) hxs
  have hut := mem_faces_of_mem_openSimplex_of_mem_space (derivedNeighborhoodCell_faces_subset K t)
    (derivedNeighborhoodCell_faces_subset K s hu) hxu hxt
  obtain ⟨d, hd, hne, rfl⟩ := derivedNeighborhoodCell_faces_subset K s hu
  obtain ⟨e, he⟩ := hne
  exact subset_or_subset_of_centroid_mem_face K hs ht (hd.mem_faces he)
    ((mem_derivedNeighborhoodCell_faces_iff_of_flag hs hd ⟨e, he⟩).mp hu e he)
    ((mem_derivedNeighborhoodCell_faces_iff_of_flag ht hd ⟨e, he⟩).mp hut e he)

open Classical in
theorem pair_centroid_mem_barycentricSubdivision_of_subset_or_subset (K : Geometry.SimplicialComplex
    ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t ∨ t ⊆ s) :
    {s.centroid ℝ id, t.centroid ℝ id} ∈ (barycentricSubdivision K).faces := by
  classical
  refine ⟨{s, t}, ⟨?_, ?_⟩, Finset.insert_nonempty _ _, by simp only [Finset.image_insert,
      Finset.image_singleton]⟩
  · intro u hu
    rcases (show u = s ∨ u = t by simpa only [Finset.mem_insert, Finset.mem_singleton] using hu)
        with rfl | rfl
    · exact hs
    · exact ht
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl subset_rfl
    · exact hst
    · exact hst.symm
    · exact Or.inl subset_rfl

open Classical in
theorem derivedNeighborhoodCell_space_inter (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t ∨ t ⊆ s) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space =
      (dualCell (barycentricSubdivision K) {s.centroid ℝ id, t.centroid ℝ id}
        (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hst)).space := by
  classical
  rw [derivedNeighborhoodCell_eq_dualCell K hs, derivedNeighborhoodCell_eq_dualCell K ht]
  simpa only [Finset.singleton_union] using dualCell_space_inter_eq_dualCell _
    (singleton_centroid_mem_barycentricSubdivision K hs)
    (singleton_centroid_mem_barycentricSubdivision K ht)
    (show {s.centroid ℝ id} ∪ {t.centroid ℝ id} ∈ (barycentricSubdivision K).faces by
      simpa only [Finset.singleton_union] using
          pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hst)

theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell_inter
    [FiniteDimensional ℝ E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t) (hst : s ⊆ t ∨ t ⊆ s) :
    IsPLBall (n + 1) ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) :=
        by
  classical
  have hcent : s.centroid ℝ id ≠ t.centroid ℝ id := fun h => hne
    (injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K) hs ht h)
  rw [derivedNeighborhoodCell_space_inter K hs ht hst]
  exact hK.barycentricSubdivision.isPLBall_dualCell _ _
    (k := 1) (Finset.card_pair hcent) (Nat.succ_le_succ (Nat.zero_le n))

theorem derivedNeighborhoodCell_space_subset (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    (derivedNeighborhoodCell K s).space ⊆ K.space := by
  classical
  intro x hx
  obtain ⟨u, hu, hxu⟩ := (derivedNeighborhoodCell K s).mem_space_iff.mp hx
  apply (secondDerived_isSubdivision K).space_eq.subset
  exact (secondDerived K).convexHull_subset_space (derivedNeighborhoodCell_faces_subset K s hu) hxu

theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell_inter_of_nonempty
    [FiniteDimensional ℝ E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ≠ t)
    (hne : ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space).Nonempty) :
    IsPLBall (n + 1) ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) :=
  hK.isPLBall_derivedNeighborhoodCell_inter hs ht hst
    (subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K hs ht hne)

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell_eq_dualCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_derivedNeighborhoodCell_faces_iff_of_flag
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell_faces_subset
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell_faces_finite
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary.isPLSphere_or_isPLBall_upperLink
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary.isPLBall_dualCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.dualCell_space_inter_eq_dualCell
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.pair_centroid_mem_barycentricSubdivision_of_subset_or_subset
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell_space_inter
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell_inter
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell_space_subset
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell_inter_of_nonempty
