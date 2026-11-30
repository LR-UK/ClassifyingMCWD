module
public import MCWDClassification.LiftedBandComponent

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Restricting the downstairs region to the base-point component does
not change the lifted component. -/
theorem preimage_component_eq_preimage_base_component
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (S : Set Y) (a : X) (ha : f a ∈ S) :
    connectedComponentIn (f ⁻¹' S) a =
      connectedComponentIn (f ⁻¹' connectedComponentIn S (f a)) a := by
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show a ∈ f ⁻¹' S from ha))
    intro x hx
    have hm := hf.continuousOn.mapsTo_connectedComponentIn
      (s := f ⁻¹' S) (a := a) ha hx
    exact connectedComponentIn_mono (f a) (image_preimage_subset f S) hm
  · exact connectedComponentIn_mono a
      (preimage_mono (connectedComponentIn_subset S (f a)))

/-- The coordinate band projects onto the whole connected downstairs
height band. Its image is open and connected by the existing covering
path-lifting result. -/
theorem coordinate_band_projects_to_base_component
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : M → ℝ) (hucont : Continuous u)
    (q : unitDisc → ℂ) (hq : Continuous q)
    (hu : ∀ x, u (p.projection x) = (q x).im)
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ)
    (E : A ≃ₜ openHorizontalBand l r)
    (hE : ∀ x : A, (E x : ℂ) = q x) (a : unitDisc) (ha : a ∈ A) :
    p.projection '' (A : Set unitDisc) =
      connectedComponentIn {y | l < u y ∧ u y < r} (p.projection a) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let S : Set M := {y | l < u y ∧ u y < r}
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const hucont).inter (isOpen_lt hucont continuous_const)
  have hqa : l < (q a).im ∧ (q a).im < r := by
    have hh := (E ⟨a, ha⟩).property
    change l < (E ⟨a, ha⟩ : ℂ).im ∧ (E ⟨a, ha⟩ : ℂ).im < r at hh
    simpa only [hE] using hh
  have has : p.projection a ∈ S := by
    change l < u (p.projection a) ∧ u (p.projection a) < r
    rw [hu a]
    exact hqa
  have hAc := coordinate_band_eq_covering_preimage_component p u q hq hu A l r E hE a ha
  rw [hAc, preimage_component_eq_preimage_base_component p.projection p.continuous S a has]
  apply image_lifted_open_region_component p _ hSo.connectedComponentIn
    ⟨⟨p.projection a, mem_connectedComponentIn has⟩, isPreconnected_connectedComponentIn⟩
    a (mem_connectedComponentIn has)

end MCWDClassification
