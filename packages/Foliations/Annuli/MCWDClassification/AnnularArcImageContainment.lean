module
public import MCWDClassification.CoordinateArcContainment
public import MCWDClassification.NearIdentityCompactImage

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- The containment needed before pulling back the arcs in Theorem 4.7:
the uniformly controlled coordinate segments lie in an image on which
the near-identity map is injective. -/
theorem eventually_coordinate_segments_in_injective_image
    {X : Type*} [MetricSpace X] (K : Set X) (hK : IsCompact K)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (ψ : ℂ → ℂ) (hψ : ContinuousOn ψ Ω)
    (A B : ℕ → X → ℂ) (f : X → ℂ) (hf : ContinuousOn f K)
    (hA : TendstoUniformlyOn A f atTop K) (hB : TendstoUniformlyOn B f atTop K)
    (hAΩ : ∀ n, MapsTo (A n) K Ω) (hBΩ : ∀ n, MapsTo (B n) K Ω)
    (hfΩ : MapsTo f K Ω)
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hbound : MapsTo (ψ ∘ f) K (ball (0 : ℂ) r)) :
    ∀ᶠ n in atTop, InjOn (g n) (closedBall (0 : ℂ) R) ∧
      ∀ x ∈ K, ψ '' segment ℝ (A n x) (B n x) ⊆
        g n '' closedBall (0 : ℂ) R := by
  have hc := eventually_coordinate_segments_subset_on_compact K hK Ω hΩ ψ hψ
    A B f hf hA hB hAΩ hBΩ hfΩ (ball (0 : ℂ) r) isOpen_ball hbound
  filter_upwards [hc,
    eventually_closedDisc_subset_image_of_locallyUniform_id g hg hlim hr hrR hR,
    eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hR] with n hn hcover hi
  exact ⟨hi, fun x hx => (hn x hx).trans (ball_subset_closedBall.trans hcover)⟩

end MCWDClassification
