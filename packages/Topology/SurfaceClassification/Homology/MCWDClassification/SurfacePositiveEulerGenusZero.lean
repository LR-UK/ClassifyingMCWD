module
/- Assembly of the author's compact-surface route from the actual
nonseparating circle, its checked centered collar, the cut inequality,
and the checked sphere-recognition/Richards comparison. -/
public import MCWDClassification.SurfaceActualCircleBicollar
public import MCWDClassification.SurfaceNonseparatingBicollarEuler
public import MCWDClassification.SurfaceActualOrientableTriangulation
public import MCWDClassification.SurfaceCompactEulerTwoGenusZero
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- Positive Euler characteristic on an actual finite closed connected
orientable surface rules out the checked nonseparating-circle cut. -/
theorem eulerChar_eq_two_of_positive_orientable_surface
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hor : IsOrientable 2 K)
    (hpositive : 0 < DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K) :
    DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K = 2 := by
  classical
  by_contra hχ
  obtain ⟨G, hGfin, hGdata⟩ :=
    hK.exists_nonseparating_annular_neighborhood K hconn hor hχ
  let : Finite G.faces := hGfin.to_subtype
  obtain ⟨hGK, hGsphere, hnonsep, N, hNfin, _hN, hNK, hNnhds, H, hH⟩ := hGdata
  let : Finite N.faces := hNfin.to_subtype
  have hJK : G.space ⊆ K.space := space_mono_of_faces_subset hGK
  obtain ⟨W, ρ, _hW, hWK, _hWnhds, hρ, hzero⟩ :=
    hK.exists_bicollar_of_given_annular_neighborhood K N hGsphere hJK hNK hNnhds hH
  have hnonpos := hK.eulerChar_nonpos_of_nonseparating_bicollar K
    hGsphere hnonsep hρ hWK hzero
  exact (not_lt_of_ge hnonpos) hpositive

/-- Positive Euler characteristic and the actual rational orientation
generator give Richards genus zero for the same compact surface. -/
theorem surfaceGenusZero_of_compact_positive_euler_and_betti_two_one
    (P : TopCat) [T2Space P] [ConnectedSpace P]
    [CompactSpace P] [ChartedSpace ℂ P]
    (hpositive : 0 < DifferentialGeometry.Homology.eulerChar ℚ P)
    (htop : DifferentialGeometry.Homology.bettiNumber ℚ P 2 = 1) :
    SurfaceGenusZero P := by
  classical
  obtain ⟨V, hV, K, hfinite, _hdim, hK, hor, hconn, ⟨e⟩, hpositiveK⟩ :=
    exists_positive_euler_orientable_triangulation P hpositive htop
  let : Fintype V := hV
  let : Finite K.faces := hfinite.to_subtype
  have hχK := eulerChar_eq_two_of_positive_orientable_surface K hK hconn hor hpositiveK
  have hχP : DifferentialGeometry.Homology.eulerChar ℚ P = 2 := by
    calc
      DifferentialGeometry.Homology.eulerChar ℚ P =
          DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of K.space) :=
        (DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph ℚ e).symm
      _ = DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K :=
        (eulerChar_eq_singular K ℚ).symm
      _ = 2 := hχK
  exact surfaceGenusZero_of_compact_eulerChar_two P hχP

end MCWDClassification
#print axioms MCWDClassification.eulerChar_eq_two_of_positive_orientable_surface
#print axioms MCWDClassification.surfaceGenusZero_of_compact_positive_euler_and_betti_two_one
