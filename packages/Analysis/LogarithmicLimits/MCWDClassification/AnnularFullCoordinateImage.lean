module
public import MCWDClassification.NearIdentityCoordinateRegionImage
public import MCWDClassification.AnnularLimitMapImage

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- A whole compact region of the translation model lies in the image of
an injective coordinate restriction of the actual disc limit maps. This
extends the joining-segment containment to a simultaneous coordinate region. -/
theorem eventually_full_annular_coordinate_region_image
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (Ω S : Set ℂ) (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (φ ψ : ℂ → ℂ) (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ψ '' S ⊆ ball (0 : ℂ) R ∧ ∀ᶠ n in atTop,
      InjOn (fun a : unitDisc => φ (G n a : ℂ)) {a | ‖(a : ℂ)‖ ≤ R} ∧
      S ⊆ (fun a : unitDisc => φ (G n a : ℂ)) '' {a | ‖(a : ℂ)‖ < R} := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun a => (G n a : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hG n))
  have ht : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hlim).congr_right
    intro x hx
    exact planeExtension_coe (fun a : unitDisc => (a : ℂ)) ⟨x, hx⟩
  obtain ⟨R, hR0, hR1, hSR, hev⟩ :=
    eventually_inverse_coordinate_region_in_injective_image g hg ht Ω S hS hSΩ ψ hψ hmψ
  refine ⟨R, hR0, hR1, hSR, ?_⟩
  filter_upwards [hev] with n hn
  constructor
  · intro a ha b hb heq
    have hab : (G n a : ℂ) = (G n b : ℂ) := by
      have h := congrArg ψ heq
      simpa only [hl _ (G n a).property, hl _ (G n b).property] using h
    apply Subtype.ext
    apply hn.1 (mem_closedBall_zero_iff.mpr ha) (mem_closedBall_zero_iff.mpr hb)
    simpa only [g, planeExtension_coe] using hab
  · intro w hw
    obtain ⟨a, ha, heq⟩ := hn.2 (mem_image_of_mem ψ hw)
    have haR : ‖a‖ < R := mem_ball_zero_iff.mp ha
    have haD : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (haR.trans hR1)
    refine ⟨⟨a, haD⟩, haR, ?_⟩
    have hga : (G n (⟨a, haD⟩ : unitDisc) : ℂ) = ψ w := by
      exact (planeExtension_coe (fun b : unitDisc => (G n b : ℂ)) (⟨a, haD⟩ : unitDisc)).symm.trans heq
    exact (congrArg φ hga).trans (hr w (hSΩ hw))

end MCWDClassification
