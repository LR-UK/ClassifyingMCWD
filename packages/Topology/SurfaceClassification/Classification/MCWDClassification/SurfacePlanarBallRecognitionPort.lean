module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original PlanarSchoenflies; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PlanarCircleRecognition
public import MCWDClassification.SurfaceBallFrontierPort
public import MCWDClassification.SurfaceBallFrontierSupplementPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension

@[expose] public section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace DifferentialGeometry.Topology.PiecewiseLinear


theorem planeComplexOfSimplicialComplex_isPure2
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces] (hK : IsPLBall 2 K.space) :
    (planeComplexOfSimplicialComplex K).IsPure2 := by
  classical
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let _ : Fintype K.vertices := hvertices.fintype
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  intro s hs
  have hsK : s.map e ∈ K.faces := (Finset.mem_filter.mp hs).2
  obtain ⟨t, ht, hst, hcard⟩ := exists_face_superset_card_eq_of_isPLBall K hK hsK
  let u : Finset K.vertices := t.subtype (fun v => v ∈ K.vertices)
  have hu : u.map e = t := Finset.subtype_map_of_mem fun v hv =>
    K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  refine ⟨u, ?_, ?_, ?_⟩
  · change u ∈ Finset.univ.filter (fun r => r.map e ∈ K.faces)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm ▸ ht⟩
  · have hsu : s.map e ⊆ u.map e := by rwa [hu]
    exact Finset.map_subset_map.mp hsu
  · change u.card = 3
    rw [← Finset.card_map e, hu, hcard]

theorem planeComplexOfSimplicialComplex_toTriangleMesh_support
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces] (hK : IsPLBall 2 K.space) :
    (planeComplexOfSimplicialComplex K).toTriangleMesh.toPlaneComplex.support = K.space := by
  rw [(planeComplexOfSimplicialComplex K).toTriangleMesh_support
    (planeComplexOfSimplicialComplex_isPure2 K hK),
    planeComplexOfSimplicialComplex_support]

theorem isPLBall_two_of_isTriangle {C : Set Plane} (hC : IsTriangle C) : IsPLBall 2 C := by
  classical
  obtain ⟨p, hp, rfl⟩ := hC
  let T : Finset Plane := Finset.univ.image p
  have hT : AffineIndependent ℝ ((↑) : T → Plane) := by
    refine affineIndependent_finset_coe hp ?_
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, rfl⟩
  have hcard : T.card = 2 + 1 := by
    rw [Finset.card_image_of_injective _ hp.injective]
    rfl
  simpa only [T, Finset.coe_image, Finset.coe_univ, image_univ] using
    isPLBall_convexHull_of_affineIndependent T hT hcard

theorem isPLBall_two_closedRegion (J : PolygonalCircle) : IsPLBall 2 J.closedRegion := by
  obtain ⟨h, F, ⟨C, hC, _, hJC⟩, _⟩ :=
    J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  have hpl : IsPLHomeomorphOn h J.closedRegion C := by
    have hF := isPLHomeomorphOn_of_finitePLHomeomorphOn F
    rwa [J.closedRegionMesh_support, hJC] at hF
  exact (isPLBall_two_of_isTriangle hC).of_isPLHomeomorphOn hpl.symm

theorem frontier_closedRegion (J : PolygonalCircle) : frontier J.closedRegion = J.carrier :=
  J.frontier_closedRegion

theorem exists_polygonalCircle_of_isPLBall_two {D : Set Plane} (hD : IsPLBall 2 D) :
    ∃ J : PolygonalCircle, J.closedRegion = D := by
  obtain ⟨J, hJ⟩ := exists_polygonalCircle_of_isPLSphere_one hD.isPLSphere_frontier
  exact ⟨J, (J.eq_closedRegion_of_isCompact_frontier_eq hD.isPolyhedron.isCompact
    hJ.symm hD.interior_nonempty).symm⟩

theorem isPLBall_two_iff_exists_polygonalCircle {D : Set Plane} :
    IsPLBall 2 D ↔ ∃ J : PolygonalCircle, J.closedRegion = D := by
  refine ⟨exists_polygonalCircle_of_isPLBall_two, ?_⟩
  rintro ⟨J, rfl⟩
  exact isPLBall_two_closedRegion J

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.planeComplexOfSimplicialComplex_isPure2
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.planeComplexOfSimplicialComplex_toTriangleMesh_support
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_two_of_isTriangle
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_two_closedRegion
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.frontier_closedRegion
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_polygonalCircle_of_isPLBall_two
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_two_iff_exists_polygonalCircle
