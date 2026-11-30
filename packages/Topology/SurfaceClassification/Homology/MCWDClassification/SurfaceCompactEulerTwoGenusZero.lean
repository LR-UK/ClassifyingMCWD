module
public import MCWDClassification.SurfaceSphereGenusZero
public import MCWDClassification.SurfaceGenusZeroEuler

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- The selected original finite sphere-recognition proof and the
actual triangulation identify the separating-circle genus-zero condition
from Euler characteristic two on the same compact surface. -/
theorem surfaceGenusZero_of_compact_eulerChar_two
    (P : Type) [TopologicalSpace P] [T2Space P] [ConnectedSpace P]
    [CompactSpace P] [ChartedSpace ℂ P]
    (hχ : DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of P) = 2) :
    SurfaceGenusZero P := by
  classical
  obtain ⟨V,hV,K,hfinite,_hdim,hK,⟨e⟩⟩ :=
    exists_finite_combinatorial_surface_of_compact_planar_atlas P
  let : Fintype V := hV
  let : Finite K.faces := hfinite.to_subtype
  let : ConnectedSpace K.space := e.connectedSpace_iff.mpr inferInstance
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hEuler : DifferentialGeometry.Topology.SimplicialComplex.faceEulerChar
      K.toPreAbstractSimplicialComplex = 2 := by
    change DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K = 2
    calc
      DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K =
          DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of K.space) :=
        eulerChar_eq_singular K ℚ
      _ = DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of P) :=
        DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph ℚ e
      _ = 2 := hχ
  have hs : IsPLSphere 2 K.space :=
    hK.isPLSphere_two_of_faceEulerChar_eq_two K hconn hEuler
  exact surfaceGenusZero_of_homeomorph_isPLSphere_two P hs e

/-- For a compact connected boundaryless surface with complex-coordinate
charts, the Richards separating-circle property agrees with Euler
characteristic two. Both implications concern the actual same surface. -/
theorem surfaceGenusZero_iff_compact_eulerChar_two
    (P : Type) [TopologicalSpace P] [T2Space P] [ConnectedSpace P]
    [CompactSpace P] [ChartedSpace ℂ P] :
    SurfaceGenusZero P ↔
      DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of P) = 2 :=
  ⟨eulerChar_eq_two_of_compact_surfaceGenusZero P,
    surfaceGenusZero_of_compact_eulerChar_two P⟩

end MCWDClassification
#print axioms MCWDClassification.surfaceGenusZero_of_compact_eulerChar_two
#print axioms MCWDClassification.surfaceGenusZero_iff_compact_eulerChar_two
