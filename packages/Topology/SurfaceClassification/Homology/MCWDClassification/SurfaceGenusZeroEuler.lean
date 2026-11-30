module
public import MCWDClassification.SurfaceNonseparatingCirclePort
public import MCWDClassification.SurfaceJordanCurveEmptyInterior
public import MCWDClassification.SurfaceGenusZero
public import MCWDClassification.FiniteJordanComponentCount
public import MCWDClassification.SurfaceClosedCombinatorialTriangulation

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- The existing nonseparating-circle theorem identifies the Euler
characteristic of a finite closed genus-zero triangulated surface. -/
theorem faceEulerChar_eq_two_of_surfaceGenusZero
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hgenus : SurfaceGenusZero K.space) :
    DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K = 2 := by
  classical
  by_contra hχ
  obtain ⟨J,hPL,hJK,hnonsep⟩ :=
    hK.exists_isPLSphere_one_isPreconnected_sdiff K hconn hχ
  have hJ : TauCeti.IsJordanCurve J := isJordanCurve_of_isPLSphere_one hPL
  let C : Set K.space := (Subtype.val : K.space → E) ⁻¹' J
  have hCJ : TauCeti.IsJordanCurve C :=
    isJordanCurve_preimage_subtype_of_subset K.space J hJ hJK
  apply hgenus C hCJ
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have heq : (Subtype.val : K.space → E) '' Cᶜ = K.space \ J := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hxK,hxJ⟩
      exact ⟨⟨x,hxK⟩,hxJ,rfl⟩
  rw [heq]
  exact hnonsep

/-- Genus zero in the separating-circle convention gives Euler
characteristic two for the same compact connected boundaryless surface.
A finite triangulation is constructed from its actual planar atlas. -/
theorem eulerChar_eq_two_of_compact_surfaceGenusZero
    (P : Type) [TopologicalSpace P] [T2Space P] [ConnectedSpace P]
    [CompactSpace P] [ChartedSpace ℂ P] (hgenus : SurfaceGenusZero P) :
    DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of P) = 2 := by
  classical
  obtain ⟨V,hV,K,hfinite,_hdim,hK,⟨e⟩⟩ :=
    exists_finite_combinatorial_surface_of_compact_planar_atlas P
  let : Fintype V := hV
  let : Finite K.faces := hfinite.to_subtype
  let : ConnectedSpace K.space := e.connectedSpace_iff.mpr inferInstance
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hKg : SurfaceGenusZero K.space := hgenus.of_homeomorph e.symm
  have hχ := faceEulerChar_eq_two_of_surfaceGenusZero K hK hconn hKg
  calc
    DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of P) =
        DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of K.space) :=
      (DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph ℚ e).symm
    _ = 2 := by
      rw [← DifferentialGeometry.Topology.PiecewiseLinear.eulerChar_eq_singular K ℚ]
      exact hχ

end MCWDClassification
#print axioms MCWDClassification.faceEulerChar_eq_two_of_surfaceGenusZero
#print axioms MCWDClassification.eulerChar_eq_two_of_compact_surfaceGenusZero
