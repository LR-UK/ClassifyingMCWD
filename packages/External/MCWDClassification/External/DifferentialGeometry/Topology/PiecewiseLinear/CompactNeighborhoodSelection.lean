module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.Mesh
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodManifold

@[expose] public section
set_option backward.isDefEq.respectTransparency false


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhood_space_subset_of_forall_face
    (K L : Geometry.SimplicialComplex ℝ E) {O : Set E}
    (hO : ∀ s ∈ L.faces, ∀ t ∈ K.faces, s.centroid ℝ id ∈ convexHull ℝ (t : Set E) →
      convexHull ℝ (t : Set E) ⊆ O) : (derivedNeighborhood K L).space ⊆ O := by
  classical
  intro x hx
  obtain ⟨u, hu, hxu⟩ := (derivedNeighborhood K L).mem_space_iff.mp hx
  obtain ⟨D, hD, hne, hL, rfl⟩ := hu
  obtain ⟨e, he, htop⟩ := hD.exists_top hne
  obtain ⟨t, ht, het⟩ := (barycentricSubdivision_isSubdivision K).exists_face_subset
    (hD.mem_faces he)
  obtain ⟨s, hs, hse⟩ := hL e he
  have hst : s.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
    het (subset_convexHull ℝ _ hse)
  apply hO s hs t ht hst
  apply het
  refine convexHull_min ?_ (convex_convexHull ℝ _) hxu
  rintro y hy
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
  exact convexHull_mono (Finset.coe_subset.mpr (htop f hf))
    (f.centroid_mem_convexHull ((barycentricSubdivision K).nonempty_of_mem_faces (hD.mem_faces hf)))

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isSubdivision_neighborhood
    [FiniteDimensional ℝ E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {C O : Set E}
    (hC : IsCompact C) (hCK : C ⊆ K.space) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ K' L : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      L.faces ⊆ K'.faces ∧ IsCombinatorialManifoldWithBoundary (n + 1) L ∧
      L.space ⊆ O ∧ ∀ x ∈ C, L.space ∈ 𝓝[K.space] x := by
  classical
  obtain ⟨δ, hδ, hthick⟩ := hC.exists_cthickening_subset_open hO hCO
  obtain ⟨J, hJ, hJfin, -, hdiam⟩ := exists_isSubdivision_diam_lt K (N := n + 1)
    (fun _ hs => hK.card_le K hs) (half_pos hδ)
  have : Finite J.faces := hJfin.to_subtype
  let Q : Set E := {x | ∀ t ∈ J.faces, x ∈ convexHull ℝ (t : Set E) →
    convexHull ℝ (t : Set E) ⊆ O}
  let L := restrict J Q
  have hCL : C ⊆ L.space := by
    intro x hx
    have hxJ : x ∈ J.space := hJ.space_eq.symm ▸ hCK hx
    obtain ⟨s, hs, hxs⟩ := J.mem_space_iff.mp hxJ
    refine L.convexHull_subset_space ⟨hs, ?_⟩ hxs
    intro y hys t ht hyt z hzt
    apply hthick
    apply mem_cthickening_of_dist_le z x δ C hx
    have hzy : dist z y < δ / 2 :=
      (dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hzt hyt).trans_lt
        (hdiam t ht)
    have hyx : dist y x < δ / 2 :=
      (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded hys hxs).trans_lt
        (hdiam s hs)
    have hzx := dist_triangle z y x
    linarith
  refine ⟨PiecewiseLinear.secondDerived J, PiecewiseLinear.derivedNeighborhood J L,
    (secondDerived_isSubdivision J).trans hJ,
    Set.toFinite _, derivedNeighborhood_faces_subset J L,
    (hK.of_isSubdivision hJ).derivedNeighborhood L, ?_, ?_⟩
  · apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst
    exact hs.2 (s.centroid_mem_convexHull (J.nonempty_of_mem_faces hs.1)) t ht hst
  · intro x hx
    rw [← hJ.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin (restrict_faces_subset J Q) (hCL hx)


end DifferentialGeometry.Topology.PiecewiseLinear
