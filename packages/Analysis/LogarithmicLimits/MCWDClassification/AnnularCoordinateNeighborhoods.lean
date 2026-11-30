module
public import MCWDClassification.CompactCoordinateNeighborhood
public import MCWDClassification.AnnularFullCoordinateImage
public import MCWDClassification.AnnularCompactEndpointRegion

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Common open coordinate neighbourhoods for the actual annulus limit
maps. Their coordinate images are the whole interior of the compact model
region, and all horizontal slices are connected simultaneously. -/
theorem exists_annular_coordinate_neighborhoods
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (Ω S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ Ω)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ψ '' S ⊆ ball (0 : ℂ) R ∧ ∃ V : ℕ → Set unitDisc,
      (∀ n, V n = {a : unitDisc | ‖(a : ℂ)‖ < R} ∩
        (fun a : unitDisc => φ (G n a : ℂ)) ⁻¹' interior S) ∧
      ∀ᶠ n in atTop,
        IsOpen (V n) ∧
        (fun a : unitDisc => φ (G n a : ℂ)) '' V n = interior S ∧
        ∀ t : ℝ, IsPreconnected ({a : unitDisc | (φ (G n a : ℂ)).im = t} ∩ V n) := by
  obtain ⟨R, hR0, hR1, hSR, hev⟩ := eventually_full_annular_coordinate_region_image
    G hG hlim Ω S hS hSΩ φ ψ hψ hmψ hl hr
  let V : ℕ → Set unitDisc := fun n => {a : unitDisc | ‖(a : ℂ)‖ < R} ∩
    (fun a : unitDisc => φ (G n a : ℂ)) ⁻¹' interior S
  refine ⟨R, hR0, hR1, hSR, V, fun _ => rfl, ?_⟩
  filter_upwards [hev] with n hn
  have hf : Continuous (fun a : unitDisc => φ (G n a : ℂ)) :=
    hφ.comp_continuous (continuous_subtype_val.comp (hG n).continuous)
      (fun a => (G n a).property)
  exact open_convex_coordinate_pullback (fun a : unitDisc => φ (G n a : ℂ))
    {a : unitDisc | ‖(a : ℂ)‖ ≤ R} {a : unitDisc | ‖(a : ℂ)‖ < R}
    (isCompact_disc_norm_sublevel R hR1) hf hn.1
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
    (fun a ha => (show ‖(a : ℂ)‖ < R from ha).le) (interior S) isOpen_interior hSc.interior
    (interior_subset.trans hn.2)

end MCWDClassification
