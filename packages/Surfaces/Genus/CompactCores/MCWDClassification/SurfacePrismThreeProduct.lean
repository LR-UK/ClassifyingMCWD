module
/- Existing convex-polytope theorem supplies the standard full-dimensional
triangle times interval model. The final factor-chart transport is the
original Prism:288-292 proof at the pinned differential-geometry source. -/
public import MCWDClassification.SurfaceConvexPolytopePort
public import MCWDClassification.SurfaceProductMapsPort
public import MCWDClassification.SurfacePolygonalSchoenfliesPort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLBall_three_prod
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {Q : Set F} (hP : IsPLBall 2 P) (hQ : IsPLBall 1 Q) :
    IsPLBall 3 (P ×ˢ Q) := by
  obtain ⟨T, hT, hcard, _, _, hRn⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  let C := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))
  have hC : IsPLBall 2 C := isPLBall_convexHull_of_affineIndependent T hT hcard
  have hpoly : IsHPolytope (C ×ˢ Icc (0 : ℝ) 1) :=
    (isHPolytope_convexHull_of_affineIndependent T hT).prod isHPolytope_Icc
  have hinter : (interior (C ×ˢ Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨(0, 1 / 2), mem_interior_iff_mem_nhds.mpr hRn, by norm_num⟩
  have hmodel : IsPLBall 3 (C ×ˢ Icc (0 : ℝ) 1) := by
    simpa using hpoly.isPLBall hinter
  obtain ⟨t, ht⟩ := hC
  obtain ⟨u, hu⟩ := isPLBall_Icc (by norm_num : (0 : ℝ) < 1)
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact hmodel.of_isPLHomeomorphOn ((ht.symm.trans hp).prodMap (hu.symm.trans hq))
end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_three_prod
