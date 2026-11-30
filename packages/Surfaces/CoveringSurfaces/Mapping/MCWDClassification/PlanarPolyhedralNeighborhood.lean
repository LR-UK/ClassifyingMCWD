module
public import MCWDClassification.PlanarAmbientTriangle
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.CompactNeighborhoodSelection
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PlanarFrontierBoundary
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.GeometricCompactness

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Schoenflies
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- A compact seed in an arbitrary open planar set has an ACTUAL finite
geometric2-manifold neighbourhood contained in that open set. Its actual
plane frontier is precisely the boundary-complex carrier. The ambient
triangle and geometric subdivisions are constructed, not added hypotheses.
No connectedness or circle classification of this finite boundary is
claimed by this intermediate theorem. -/
theorem exists_finite_planar_manifold_neighbourhood
    {K U : Set Plane} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ L : Geometry.SimplicialComplex ℝ Plane, L.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 L ∧ IsCompact L.space ∧
      K ⊆ interior L.space ∧ L.space ⊆ U ∧
      frontier L.space = (@boundaryComplex _ _ _ (Classical.decEq _) 2 L).space := by
  classical
  obtain ⟨P, hPfin, hPm, _, hKP⟩ := exists_finite_planar_triangle_around_compact hK
  let : Finite P.faces := hPfin.to_subtype
  obtain ⟨P', L, _, hP'fin, hLP', hLm, hLO, hnhds⟩ :=
    hPm.exists_isSubdivision_neighborhood (n := 1) hK
      (fun x hx => interior_subset (hKP hx)) (hU.inter isOpen_interior)
      (fun x hx => ⟨hKU hx, hKP hx⟩)
  have hLfin : L.faces.Finite := hP'fin.subset hLP'
  let : Finite L.faces := hLfin.to_subtype
  refine ⟨L, hLfin, hLm,
    DifferentialGeometry.Topology.SimplicialComplex.isCompact_geometricSpace L,
    ?_, fun x hx => (hLO hx).1, frontier_space_eq_boundaryComplex_space_plane hLm⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have hLx := hnhds x hx
  rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hKP hx))] at hLx

end MCWDClassification
