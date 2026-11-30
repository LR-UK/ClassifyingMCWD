module
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.PolygonalPolyhedron
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
public import Schoenflies.Plane

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Schoenflies
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- Any actual compact planar seed lies strictly inside a finite geometric
triangular2-manifold with boundary. The enclosing triangle, affine
independence and PL-ball certificate all reuse existing checked sources. -/
theorem exists_finite_planar_triangle_around_compact
    {K : Set Plane} (hK : IsCompact K) :
    ∃ P : Geometry.SimplicialComplex ℝ Plane, P.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 P ∧ IsCompact P.space ∧ K ⊆ interior P.space := by
  classical
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  let R := max 1 r + 1
  have hR : 0 < R := by dsimp [R]; have := le_max_left (1 : ℝ) r; linarith
  let v := LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.enclosingTriangleVertices R
  have hv : AffineIndependent ℝ v := LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.enclosingTriangleVertices_affineIndependent hR
  let T := Finset.univ.image v
  have hTrange : (T : Set Plane) = range v := by ext x; simp [T]
  have hTi : AffineIndependent ℝ ((↑) : T → Plane) := by
    change AffineIndependent ℝ ((↑) : ↥(T : Set Plane) → Plane)
    rw [hTrange]
    exact hv.range
  have hcard : T.card = 3 := by simp [T, Finset.card_image_of_injective _ hv.injective]
  have hTne : T.Nonempty := by
    exact Finset.card_pos.mp (by rw [hcard]; decide)
  let P := simplexComplex T hTi
  have hPfin : P.faces.Finite := simplexComplex_faces_finite T hTi
  let : Finite P.faces := hPfin.to_subtype
  have hPspace : P.space = convexHull ℝ (T : Set Plane) := simplexComplex_space T hTi hTne
  have hBall : IsPLBall 2 P.space := by
    rw [hPspace]
    exact isPLBall_convexHull_of_affineIndependent T hTi hcard
  have hBP : ball (0 : Plane) R ⊆ P.space := by
    rw [hPspace, hTrange]
    exact ball_subset_closedBall.trans (LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.closedBall_subset_enclosingTriangle hR)
  refine ⟨P, hPfin, hBall.isCombinatorialManifoldWithBoundary, ?_, ?_⟩
  · rw [hPspace]
    exact T.finite_toSet.isCompact_convexHull ℝ
  · have hBi : ball (0 : Plane) R ⊆ interior P.space :=
      isOpen_ball.subset_interior_iff.mpr hBP
    intro x hx
    apply hBi
    have hxr := mem_closedBall_zero_iff.mp (hr hx)
    apply mem_ball_zero_iff.mpr
    have hrr : r < R := by dsimp [R]; linarith [le_max_right (1 : ℝ) r]
    exact hxr.trans_lt hrr

end MCWDClassification
