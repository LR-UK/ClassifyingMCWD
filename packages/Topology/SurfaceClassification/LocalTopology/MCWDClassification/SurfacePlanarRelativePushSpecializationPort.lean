module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original PlanarSchoenflies; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfacePlanarRelativePushPort

@[expose] public section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace DifferentialGeometry.Topology.PiecewiseLinear


theorem exists_isPLHomeomorphOn_remove_geometricallyFree_triangle_fixing_frontier
    (M : TriangleMesh) (hM : IsPLBall 2 M.toPlaneComplex.support)
    (T : M.Triangle) (hfree : M.IsGeometricallyFreeTriangle T)
    (hmore : 1 < M.triangles.card) {U : Set Plane} (hU : IsOpen U)
    (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
      EqOn g id (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1) ∧
      g '' M.toPlaneComplex.support = (M.eraseTriangle T.1).toPlaneComplex.support ∧
      IsPLBall 2 (M.eraseTriangle T.1).toPlaneComplex.support := by
  obtain ⟨g, hg, hfix, hboundary, -, himage, hball⟩ :=
    exists_isPLHomeomorphOn_remove_geometricallyFree_triangle_fixing_frontier_and_family
      M hM T hfree hmore hU hTU (fun i : Empty => isEmptyElim i)
        (fun _ _ i => isEmptyElim i)
  exact ⟨g, hg, hfix, hboundary, himage, hball⟩

theorem exists_isPLHomeomorphOn_remove_geometricallyFree_triangle
    (M : TriangleMesh) (hM : IsPLBall 2 M.toPlaneComplex.support)
    (T : M.Triangle) (hfree : M.IsGeometricallyFreeTriangle T)
    (hmore : 1 < M.triangles.card) {U : Set Plane} (hU : IsOpen U)
    (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
      g '' M.toPlaneComplex.support = (M.eraseTriangle T.1).toPlaneComplex.support ∧
      IsPLBall 2 (M.eraseTriangle T.1).toPlaneComplex.support := by
  obtain ⟨g, hg, hfix, -, himage, hball⟩ :=
    exists_isPLHomeomorphOn_remove_geometricallyFree_triangle_fixing_frontier
      M hM T hfree hmore hU hTU
  exact ⟨g, hg, hfix, himage, hball⟩

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_remove_geometricallyFree_triangle_fixing_frontier
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_remove_geometricallyFree_triangle
