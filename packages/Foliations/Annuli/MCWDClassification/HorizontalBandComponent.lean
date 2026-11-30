module
public import MCWDClassification.CoordinatePreimageComponent
public import MCWDClassification.HorizontalBandHomeomorph

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
namespace MCWDClassification

/-- The lifted coordinate band is the full component of the preimage
of its horizontal interval. Connectedness follows from the convex model band. -/
theorem horizontal_band_domain_eq_preimage_component
    (q : unitDisc → ℂ) (hq : Continuous q)
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ)
    (E : A ≃ₜ openHorizontalBand l r)
    (hE : ∀ x : A, (E x : ℂ) = q x) (a : unitDisc) (ha : a ∈ A) :
    (A : Set unitDisc) = connectedComponentIn {x | l < (q x).im ∧ (q x).im < r} a := by
  have hc : IsPreconnected (openHorizontalBand l r : Set ℂ) := by
    exact ((convex_Ioo l r).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  let : PreconnectedSpace (openHorizontalBand l r) := isPreconnected_iff_preconnectedSpace.mp hc
  have hAi : (fun x : openHorizontalBand l r => (E.symm x : unitDisc)) '' univ =
      (A : Set unitDisc) := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact (E.symm y).property
    · intro hx
      exact ⟨E ⟨x, hx⟩, mem_univ _, by simp⟩
  have hAc : IsPreconnected (A : Set unitDisc) := by
    rw [← hAi]
    exact isPreconnected_univ.image _
      (continuous_subtype_val.comp E.symm.continuous).continuousOn
  exact open_coordinate_domain_eq_preimage_component q hq A A.isOpen hAc
    (openHorizontalBand l r) E hE a ha

end MCWDClassification
