module
public import MCWDClassification.SurfaceNonorientableTopHomologyPort
public import MCWDClassification.SurfaceActualRationalTopHomology
public import MCWDClassification.SurfaceGenusZeroEuler

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- The selected original nonorientable homology calculation proves
orientability from rational second Betti number one on the same carrier. -/
theorem isOrientable_of_betti_two_eq_one
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (htop : DifferentialGeometry.Homology.bettiNumber ℚ (TopCat.of K.space) 2 = 1) :
    IsOrientable 2 K := by
  classical
  by_contra hnot
  have hz := hK.bettiNumber_two_eq_zero_of_not_isOrientable K hconn hnot
  rw [htop] at hz
  norm_num at hz

/-- The actual finite triangulation of a compact planar-charted surface
inherits both its positive Euler characteristic and its orientability
from the checked rational top-homology generator. -/
theorem exists_positive_euler_orientable_triangulation
    (P : TopCat.{0}) [T2Space P] [ConnectedSpace P]
    [CompactSpace P] [ChartedSpace ℂ P]
    (hpositive : 0 < DifferentialGeometry.Homology.eulerChar ℚ P)
    (htop : DifferentialGeometry.Homology.bettiNumber ℚ P 2 = 1) :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)),
      ∃ hfinite : K.faces.Finite,
      letI : Finite K.faces := hfinite.to_subtype
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      IsCombinatorialManifold 2 K ∧ IsOrientable 2 K ∧
      IsConnected K.space ∧ Nonempty (K.space ≃ₜ P) ∧
      0 < DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K := by
  classical
  obtain ⟨V,hV,K,hfinite,hdim,hK,⟨e⟩⟩ :=
    exists_finite_combinatorial_surface_of_compact_planar_atlas P
  let : Fintype V := hV
  let : Finite K.faces := hfinite.to_subtype
  let : ConnectedSpace K.space := e.connectedSpace_iff.mpr inferInstance
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have htopK : DifferentialGeometry.Homology.bettiNumber ℚ (TopCat.of K.space) 2 = 1 :=
    bettiNumber_eq_one_of_homeomorph (TopCat.of K.space) P e 2 htop
  have hor := isOrientable_of_betti_two_eq_one K hK hconn htopK
  have hχ : DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K =
      DifferentialGeometry.Homology.eulerChar ℚ P :=
    (eulerChar_eq_singular K ℚ).trans
      (DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph ℚ e)
  refine ⟨V,hV,K,hfinite,hdim,hK,hor,hconn,⟨e⟩,?_⟩
  change 0 < DifferentialGeometry.Topology.PiecewiseLinear.eulerChar K
  exact hχ.symm ▸ hpositive

end MCWDClassification
#print axioms MCWDClassification.isOrientable_of_betti_two_eq_one
#print axioms MCWDClassification.exists_positive_euler_orientable_triangulation
