module
public import MCWDClassification.PlanarPolygonalBoundaryNeighborhood
public import MCWDClassification.ConnectedPlanarSeedNeighborhood
public import MCWDClassification.JordanFrontierHomeomorph
public import EremenkosConjecture.ComplexJordanNeighbourhood

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- An actual connected relatively compact Jordan-bordered neighbourhood
of a compact connected complex-plane seed, with frontier avoiding ANY
specified countable set. The finite neighbourhood, connected component,
whole boundary curves and avoiding translation are all constructed.
There is no initial-neighbourhood or boundary-avoidance hypothesis. -/
theorem exists_connected_jordan_neighbourhood_avoiding_countable
    {K G N : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hG : IsOpen G) (hKG : K ⊆ G) (hN : N.Countable) :
    ∃ U : Set ℂ, ∃ s : Finset (Set ℂ), IsOpen U ∧ IsConnected U ∧
      IsCompact (closure U) ∧ K ⊆ U ∧ closure U ⊆ G ∧
      (∀ C ∈ s, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) ∧
      frontier U = ⋃ C ∈ s, C ∧ Disjoint (frontier U) N := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨S, s, hS, hKe, hSeG, hJ, _, hd, hfront⟩ :=
    exists_compact_planar_polygonal_boundary_neighbourhood (hK.image e.continuous)
      (e.isOpenMap G hG) (image_mono hKG)
  let S₀ := e.symm '' S
  have hS₀ : IsCompact S₀ := hS.image e.symm.continuous
  have hKS₀ : K ⊆ interior S₀ := by
    change K ⊆ interior (e.symm '' S)
    rw [← e.symm.image_interior]
    intro x hx
    exact ⟨e x, hKe (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  have hS₀G : S₀ ⊆ G := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hSeG hy
    simpa only [e.symm_apply_apply] using hz
  obtain ⟨t, _, hJt, hdt, hFt⟩ := exists_finite_jordan_frontier_homeomorph e.symm S s hJ hd hfront
  obtain ⟨A, u, hut, hAo, hAc, hAk, hKA, hclAS, hFA⟩ :=
    exists_connected_jordan_seed_component hKc hS₀ hKS₀ t hJt hdt hFt
  exact exists_jordan_neighbourhood_avoiding_countable_of_neighbourhood hK hAo hAc hAk hKA
    hG (hclAS.trans hS₀G) hN u (fun C h => hJt C (hut h))
      (fun C hC D hD hne => hdt C (hut hC) D (hut hD) hne) hFA

end MCWDClassification
