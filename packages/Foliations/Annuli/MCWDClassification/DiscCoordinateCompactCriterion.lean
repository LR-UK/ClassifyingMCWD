module
public import MCWDClassification.CompactDiscLeafCriterion
public import MCWDClassification.DiscLocallyUniformConvergence
public import MCWDClassification.CoordinateLeafConnectedness

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The uniform criterion for actual holomorphic disc maps, without plane
extensions in the conclusion. -/
theorem disc_maps_eventually_leaf_iff_coordinate
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hψ : ContinuousOn ψ Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    {r : ℝ} (hr1 : r < 1) :
    ∀ᶠ n in atTop, ∀ (ℓ : ℂ →ₗ[ℝ] ℝ) (a b : unitDisc),
      ‖(a : ℂ)‖ ≤ r → ‖(b : ℂ)‖ ≤ r →
      (b ∈ levelComponent (fun z : unitDisc => ℓ (φ (G n z))) a ↔
        ℓ (φ (G n a)) = ℓ (φ (G n b))) := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun z => (G n z : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hG n))
  have hgp : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hlim).congr_right
    intro z hz
    exact planeExtension_coe (fun u : unitDisc => (u : ℂ)) ⟨z, hz⟩
  simpa only [g, planeExtension_coe] using
    eventually_disc_leaf_iff_coordinate_on_closedDisc g hg hgp Ω hΩ φ ψ hφ hmφ hψ hmψ hl hr hr1

/-- Compact-disc leaf criterion in the parabolic limit-group coordinates.
Both real and imaginary coordinate leaves are covered by the linear functional. -/
theorem boundaryCayley_eventually_leaf_iff_coordinate
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop) (p : Circle)
    {r : ℝ} (hr1 : r < 1) :
    ∀ᶠ n in atTop, ∀ (ℓ : ℂ →ₗ[ℝ] ℝ) (a b : unitDisc),
      ‖(a : ℂ)‖ ≤ r → ‖(b : ℂ)‖ ≤ r →
      (b ∈ levelComponent (fun z : unitDisc => ℓ (boundaryCayley p (G n z))) a ↔
        ℓ (boundaryCayley p (G n a)) = ℓ (boundaryCayley p (G n b))) := by
  exact disc_maps_eventually_leaf_iff_coordinate G hG hlim
    translationHalfPlane (convex_halfSpace_im_gt 0) (boundaryCayley p) (boundaryCayleyInv p)
    (analyticOnNhd_boundaryCayley p).continuousOn (boundaryCayley_mapsTo p)
    (analyticOnNhd_boundaryCayleyInv p).continuousOn (boundaryCayleyInv_mapsTo p)
    (fun z hz => boundaryCayleyInv_boundaryCayley p hz)
    (fun z hz => boundaryCayley_boundaryCayleyInv p hz) hr1

/-- Compact-disc leaf criterion in the hyperbolic limit-group strip coordinates. -/
theorem boundaryStrip_eventually_leaf_iff_coordinate
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop) (p : Circle) (x : ℝ)
    {r : ℝ} (hr1 : r < 1) :
    ∀ᶠ n in atTop, ∀ (ℓ : ℂ →ₗ[ℝ] ℝ) (a b : unitDisc),
      ‖(a : ℂ)‖ ≤ r → ‖(b : ℂ)‖ ≤ r →
      (b ∈ levelComponent (fun z : unitDisc => ℓ (boundaryStrip p x (G n z))) a ↔
        ℓ (boundaryStrip p x (G n a)) = ℓ (boundaryStrip p x (G n b))) := by
  exact disc_maps_eventually_leaf_iff_coordinate G hG hlim
    (translationStrip Real.pi) ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi))
    (boundaryStrip p x) (boundaryStripInv p x)
    (analyticOnNhd_boundaryStrip p x).continuousOn (boundaryStrip_mapsTo p x)
    (analyticOnNhd_boundaryStripInv p x).continuousOn (boundaryStripInv_mapsTo p x)
    (fun z hz => boundaryStripInv_boundaryStrip p x hz)
    (fun z hz => boundaryStrip_boundaryStripInv p x hz) hr1

end MCWDClassification
