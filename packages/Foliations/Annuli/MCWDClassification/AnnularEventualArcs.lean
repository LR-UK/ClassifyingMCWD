module
public import MCWDClassification.AnnularCoordinatePullbackArc
public import MCWDClassification.AnnularCompactEndpointRegion

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                     
                                                            -/
theorem eventually_annular_coordinate_arcs_with_coordinate
    (G : ℕ → unitDisc → unitDisc)
    (hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (hfree : ∀ᶠ n in atTop, ∀ z : unitDisc, (e n).val z ≠ z)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ)
    (hlevel : ∀ᶠ n in atTop, ∀ z : unitDisc,
      ℓ (φ (G n z : ℂ)) = ℓ (φ (G n ((e n).val z) : ℂ)))
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
        β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = (e n).val z ∧
        (∀ t, ‖(β t : ℂ)‖ ≤ R) ∧
        (∀ t, ℓ (φ (G n (β t) : ℂ)) = ℓ (φ (G n z : ℂ))) ∧
        (e n).val z ∈ levelComponent (fun a => ℓ (φ (G n a : ℂ))) z ∧
        (∀ t, φ (G n (β t) : ℂ) =
          AffineMap.lineMap (φ (G n z : ℂ)) (φ (G n ((e n).val z) : ℂ)) (t : ℝ)) := by
  have hbounds := eventually_deck_endpoints_in_norm_sublevel e he K hK hrR
    (fun z hz => (mem_ball_zero_iff.mp (hKr z hz)).le)
  have himage := annular_segments_in_limit_map_image G hhol hG e he Ω hΩ φ ψ
    hφ hψ hmφ hl K hK hr hrR hR hKr
  filter_upwards [hbounds, himage, hfree, hlevel] with n hn hi hfn hln
  intro z hz
  exact exists_disc_coordinate_pullback_arc_with_coordinate (G n) _ (isCompact_disc_norm_sublevel R hR)
    (hhol n).continuous.continuousOn hi.1 Ω hΩ φ ψ hψ hmψ hmφ hl hright ℓ
    z ((e n).val z) (hn z hz).1 (hn z hz).2 (hfn z).symm (hln z) (hi.2 z hz)

theorem eventually_annular_coordinate_arcs
    (G : ℕ → unitDisc → unitDisc)
    (hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (hfree : ∀ᶠ n in atTop, ∀ z : unitDisc, (e n).val z ≠ z)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ)
    (hlevel : ∀ᶠ n in atTop, ∀ z : unitDisc,
      ℓ (φ (G n z : ℂ)) = ℓ (φ (G n ((e n).val z) : ℂ)))
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
        β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = (e n).val z ∧
        (∀ t, ‖(β t : ℂ)‖ ≤ R) ∧
        (∀ t, ℓ (φ (G n (β t) : ℂ)) = ℓ (φ (G n z : ℂ))) ∧
        (e n).val z ∈ levelComponent (fun a => ℓ (φ (G n a : ℂ))) z := by
  have h := eventually_annular_coordinate_arcs_with_coordinate G hhol hG e he hfree
    Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright ℓ hlevel K hK hr hrR hR hKr
  filter_upwards [h] with n hn
  intro z hz
  obtain ⟨β, hi, h0, h1, hb, hℓ, hc, _⟩ := hn z hz
  exact ⟨β, hi, h0, h1, hb, hℓ, hc⟩
/-- Equivariance and the real-translation action give the imaginary-level
identity used for the contracting-leaf arcs; it is not an extra geometric
assumption on the endpoints. -/
theorem imaginary_level_eq_of_translation_equivariance
    (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (G : unitDisc → unitDisc) (e : DiscAut) (E : H)
    (hEq : ∀ z, G (e.val z) = E.val.val (G z)) (z : unitDisc) :
    (φ (G z : ℂ)).im = (φ (G (e.val z) : ℂ)).im := by
  obtain ⟨t, ht⟩ := htrans E.val E.property
  rw [hEq z, ht (G z)]
  simp
end MCWDClassification

