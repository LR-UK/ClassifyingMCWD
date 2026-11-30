module
public import MCWDClassification.AnnularEndpointConvergence
public import MCWDClassification.AnnularArcImageContainment

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification

/-- The manuscript's actual joining segments, with endpoints G_n(z) and
G_n(gamma_n(z)), eventually stay in any open neighbourhood of the compact
initial disc set. -/
theorem annular_actual_segments_eventually_subset
    (G : ℕ → unitDisc → unitDisc) (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (K : Set unitDisc) (hK : IsCompact K) (U : Set ℂ) (hU : IsOpen U)
    (hKU : ∀ z ∈ K, (z : ℂ) ∈ U) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      ψ '' segment ℝ (φ (G n z : ℂ)) (φ (G n ((e n).val z) : ℂ)) ⊆ U := by
  have hc : Continuous (fun z : unitDisc => φ (z : ℂ)) :=
    hφ.comp_continuous continuous_subtype_val (fun z => z.property)
  obtain ⟨ha, hb⟩ := annular_endpoint_coordinates_tendstoUniformlyOn G hG e he _ hc K hK
  apply eventually_coordinate_segments_subset_on_compact K hK Ω hΩ ψ hψ
    (fun n z => φ (G n z : ℂ)) (fun n z => φ (G n ((e n).val z) : ℂ))
    (fun z => φ (z : ℂ)) hc.continuousOn ha hb
    (fun n z _ => hmφ (G n z).property)
    (fun n z _ => hmφ (G n ((e n).val z)).property)
    (fun z _ => hmφ z.property) U hU
  intro z hz
  change ψ (φ (z : ℂ)) ∈ U
  rw [hl z z.property]
  exact hKU z hz

/-- Containment in the actual near-identity image, together with its
injectivity, for the two endpoint families of Theorem 4.7. -/
theorem annular_actual_segments_in_injective_image
    (G : ℕ → unitDisc → unitDisc) (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (K : Set unitDisc) (hK : IsCompact K)
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hglim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, InjOn (g n) (closedBall (0 : ℂ) R) ∧
      ∀ z ∈ K, ψ '' segment ℝ (φ (G n z : ℂ))
        (φ (G n ((e n).val z) : ℂ)) ⊆ g n '' closedBall (0 : ℂ) R := by
  have hc := annular_actual_segments_eventually_subset G hG e he Ω hΩ φ ψ
    hφ hψ hmφ hl K hK (ball (0 : ℂ) r) isOpen_ball hKr
  filter_upwards [hc,
    eventually_closedDisc_subset_image_of_locallyUniform_id g hg hglim hr hrR hR,
    eventually_injOn_closedDisc_of_locallyUniform_id g hg hglim hR] with n hn hcover hi
  exact ⟨hi, fun z hz => (hn z hz).trans (ball_subset_closedBall.trans hcover)⟩

end MCWDClassification
