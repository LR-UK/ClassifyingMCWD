module
public import MCWDClassification.PlanarPolyhedralNeighborhood
public import MCWDClassification.PolygonalCirclePredicates
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.FiniteBoundaryCircles

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- An actual compact planar neighbourhood with finite PAIRWISE DISJOINT
polygonal Jordan frontier is constructed around any compact seed in any
open set. The circles are the exact physical boundary-complex components;
no arbitrary square-union or face-cycle disjointness is assumed. The
actual cyclic vertices and segments are retained as witnesses. -/
theorem exists_compact_planar_polygonal_circle_boundary_neighbourhood
    {K U : Set Plane} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ S : Set Plane, ∃ s : Finset (Set Plane), IsCompact S ∧ K ⊆ interior S ∧ S ⊆ U ∧
      (∀ C ∈ s, TauCeti.IsJordanCurve C) ∧ (∀ C ∈ s, IsPolygonal C) ∧
      (∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) ∧ frontier S = ⋃ C ∈ s, C ∧
      (∀ C ∈ s, ∃ J : LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle, J.carrier = C) := by
  classical
  let : DecidableEq Plane := Classical.decEq _
  obtain ⟨L, hLfin, hLm, hLc, hKL, hLU, hfront⟩ :=
    exists_finite_planar_manifold_neighbourhood hK hU hKU
  let : Finite L.faces := hLfin.to_subtype
  let B := @boundaryComplex _ _ _ (Classical.decEq _) 2 L
  let : Finite B.faces := by
    simpa only [B] using (boundaryComplex_faces_finite 2 L).to_subtype
  have hBm : IsCombinatorialManifold 1 B := by
    simpa only [B] using (isCombinatorialManifold_boundaryComplex L hLm)
  obtain ⟨n, C, hC, hdis, hBC⟩ := hBm.exists_iUnion_isPLSphere_one
  choose J hJ using fun i => exists_polygonalCircle_of_isPLSphere_one (hC i)
  let s := Finset.univ.image C
  have hJord : ∀ D ∈ s, TauCeti.IsJordanCurve D := by
    intro D hDs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hDs
    rw [← hJ i]
    exact isJordanCurve_polygonalCircle (J i)
  have hpoly : ∀ D ∈ s, IsPolygonal D := by
    intro D hDs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hDs
    rw [← hJ i]
    exact isPolygonal_polygonalCircle (J i)
  have hd : ∀ D ∈ s, ∀ E ∈ s, D ≠ E → Disjoint D E := by
    intro D hDs E hEs hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hDs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hEs
    exact hdis (fun hij => hne (congrArg C hij))
  have hu : (⋃ i, C i) = ⋃ D ∈ s, D := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨C i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hxi⟩
    · intro hx
      obtain ⟨D, hDs, hxD⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hDs
      exact mem_iUnion.mpr ⟨i, hxD⟩
  refine ⟨L.space, s, hLc, hKL, hLU, hJord, hpoly, hd,
    hfront.trans (by simpa only [B] using (hBC.trans hu)), ?_⟩
  intro D hDs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hDs
  exact ⟨J i, hJ i⟩

end MCWDClassification
