module
public import MCWDClassification.DownstairsBandComponent

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Package the actual downstairs connected height band as an open surface
region, with the constructed band exactly its lifted component. -/
theorem exists_downstairs_band_lifted_region
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : M → ℝ) (hucont : Continuous u)
    (q : unitDisc → ℂ) (hq : Continuous q)
    (hu : ∀ x, u (p.projection x) = (q x).im)
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ)
    (E : A ≃ₜ openHorizontalBand l r)
    (hE : ∀ x : A, (E x : ℂ) = q x) (a : unitDisc) (ha : a ∈ A) :
    ∃ B : TopologicalSpace.Opens M,
      (B : Set M) = connectedComponentIn {y | l < u y ∧ u y < r} (p.projection a) ∧
      IsConnected (B : Set M) ∧ p.projection a ∈ B ∧
      A = liftedOpenRegion p B a ∧ p.projection '' (A : Set unitDisc) = B := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let S : Set M := {y | l < u y ∧ u y < r}
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const hucont).inter (isOpen_lt hucont continuous_const)
  let B : TopologicalSpace.Opens M :=
    ⟨connectedComponentIn S (p.projection a), hSo.connectedComponentIn⟩
  have him := coordinate_band_projects_to_base_component p u hucont q hq hu A l r E hE a ha
  have hab : p.projection a ∈ B := him.subset (mem_image_of_mem p.projection ha)
  have has : p.projection a ∈ S := connectedComponentIn_subset S (p.projection a) hab
  refine ⟨B, rfl, ⟨⟨p.projection a, hab⟩, isPreconnected_connectedComponentIn⟩, hab, ?_, him⟩
  apply TopologicalSpace.Opens.ext
  change (A : Set unitDisc) = connectedComponentIn
    (p.projection ⁻¹' connectedComponentIn S (p.projection a)) a
  rw [← preimage_component_eq_preimage_base_component p.projection p.continuous S a has]
  exact coordinate_band_eq_covering_preimage_component p u q hq hu A l r E hE a ha

end MCWDClassification
