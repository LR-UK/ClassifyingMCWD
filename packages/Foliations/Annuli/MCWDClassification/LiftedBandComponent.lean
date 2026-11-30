module
public import MCWDClassification.HorizontalBandComponent
public import MCWDClassification.HolomorphicLiftedRegionProjection

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Identify the constructed coordinate band with a component of the
actual covering preimage of the downstairs harmonic interval. -/
theorem coordinate_band_eq_covering_preimage_component
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : M → ℝ) (q : unitDisc → ℂ) (hq : Continuous q)
    (hu : ∀ x, u (p.projection x) = (q x).im)
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ)
    (E : A ≃ₜ openHorizontalBand l r)
    (hE : ∀ x : A, (E x : ℂ) = q x) (a : unitDisc) (ha : a ∈ A) :
    (A : Set unitDisc) = connectedComponentIn
      (p.projection ⁻¹' {y | l < u y ∧ u y < r}) a := by
  have heq : p.projection ⁻¹' {y | l < u y ∧ u y < r} =
      {x | l < (q x).im ∧ (q x).im < r} := by
    ext x
    change (l < u (p.projection x) ∧ u (p.projection x) < r) ↔ _
    rw [hu x]
    rfl
  rw [heq]
  exact horizontal_band_domain_eq_preimage_component q hq A l r E hE a ha

end MCWDClassification
