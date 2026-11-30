module
public import MCWDClassification.DiscExcisionEuler
public import MCWDClassification.JordanDomainManifold
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- The actual compact Jordan-bordered planar closure has finite singular
homology, by its proved geometric triangulation and the reused Euler bridge. -/
theorem finiteHomologyType_jordan_closure
    (k : Type) [Field k] {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hcompact : IsCompact (closure U))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    finiteHomologyType k (TopCat.of ↥(closure U)) := by
  obtain ⟨V, iV, K, hfaces, _, ⟨e⟩⟩ :=
    exists_finite_geometric_complex_of_jordan_closure hU hUc hcompact s hJ hdis hfront
  let := iV
  let : Fintype K.faces := hfaces.fintype
  exact (finiteHomologyType_iff_of_homeomorph k
    (X := TopCat.of K.space) (Y := TopCat.of ↥(closure U)) e).mp
    (DifferentialGeometry.Topology.SimplicialComplex.finiteHomologyType_geometricSpace K k)

/-- Actual compact Jordan-domain excision: deleting the specified disjoint
closed-disc interiors subtracts their number from χ. Atlas and homology
finiteness are constructed from the original Jordan boundary assumptions. -/
theorem jordan_closure_disc_excision_euler_characteristic
    (k : Type) [Field k] {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hcompact : IsCompact (closure U))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C)
    {ι : Type*} [Fintype ι] (K : ι → Set ℂ)
    (hK : ∀ i, IsClosedTopologicalDisc (K i))
    (hKd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hsub : ∀ i, K i ⊆ U) :
    finiteHomologyType k (TopCat.of ↥(closure U \ ⋃ i, interior (K i))) ∧
      eulerChar k (TopCat.of ↥(closure U \ ⋃ i, interior (K i))) =
        eulerChar k (TopCat.of ↥(closure U)) - (Fintype.card ι : ℤ) := by
  have hfinite := finiteHomologyType_jordan_closure k hU hUc hcompact s hJ hdis hfront
  obtain ⟨c, _, hint⟩ :=
    exists_jordan_closure_chartedSpace_boundary hU hUc s hJ hdis hfront
  let := c
  refine finite_disc_excision_euler_characteristic k (closure U) K hK hKd
    (fun i => (hsub i).trans subset_closure) ?_ hfinite
  intro i x hx
  change x ∈ (modelWithCornersEuclideanHalfSpace 2).interior ↥(closure U)
  rw [hint]
  exact hsub i hx

end MCWDClassification
