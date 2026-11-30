module
/- Assembly of the supplied circle-subcomplex case of the pinned annular
neighbourhood proof. The arbitrary-circle mesh selection is unnecessary
because the checked nonseparating-circle construction supplies its actual
subcomplex. No genus conclusion or collar is assumed here. -/
public import MCWDClassification.SurfaceCircleAnnulusPort
public import MCWDClassification.SurfaceNonseparatingCircleSubcomplex
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodManifold
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_annular_neighborhood_of_circle_subcomplex
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hLK : L.faces ⊆ K.faces) (hL : IsCombinatorialManifold 1 L)
    (hconn : IsConnected L.space) :
    ∃ (N : Geometry.SimplicialComplex ℝ E) (_hNfin : N.faces.Finite),
      IsCombinatorialManifoldWithBoundary 2 N ∧ N.space ⊆ K.space ∧
      (∀ x ∈ L.space, N.space ∈ 𝓝[K.space] x) ∧
      ∃ H : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) N.space := by
  classical
  exact ⟨derivedNeighborhood K L, derivedNeighborhood_faces_finite K L,
    hK.derivedNeighborhood L, derivedNeighborhood_space_subset K L,
    fun _ hx => derivedNeighborhood_mem_nhdsWithin hLK hx,
    exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle K L hK hLK hL hconn hor⟩

theorem IsCombinatorialManifold.exists_nonseparating_annular_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hor : IsOrientable 2 K) (hχ : eulerChar K ≠ 2) :
    ∃ (G : Geometry.SimplicialComplex ℝ E) (hGfin : G.faces.Finite),
      letI : Finite G.faces := hGfin.to_subtype
      G.faces ⊆ K.faces ∧ IsPLSphere 1 G.space ∧
      IsPreconnected (K.space \ G.space) ∧
      ∃ (N : Geometry.SimplicialComplex ℝ E) (_hNfin : N.faces.Finite),
        IsCombinatorialManifoldWithBoundary 2 N ∧ N.space ⊆ K.space ∧
        (∀ x ∈ G.space, N.space ∈ 𝓝[K.space] x) ∧
        ∃ H : (Fin 3 → ℝ) × ℝ → E,
          IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) N.space := by
  classical
  obtain ⟨G, hGfin, hGdata⟩ := hK.exists_nonseparating_circle_subcomplex K hconn hχ
  let : Finite G.faces := hGfin.to_subtype
  obtain ⟨hGK, hG, hGconn, hGsphere, hGcomp⟩ := hGdata
  exact ⟨G, hGfin, hGK, hGsphere, hGcomp,
    exists_annular_neighborhood_of_circle_subcomplex K G
      hK.isCombinatorialManifoldWithBoundary hor hGK hG hGconn⟩

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_annular_neighborhood_of_circle_subcomplex
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifold.exists_nonseparating_annular_neighborhood
