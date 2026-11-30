module
public import MCWDClassification.DiscCoverFinitePlaneRadialLimits
public import MCWDClassification.TargetBallPreimageOmitsSourceBall
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex MeasureTheory AreaDeficit.Surfaces
open scoped Topology Real ENNReal Manifold
namespace MCWDClassification

/-- Actual target-disc preimage component application. Its universal cover
has finite plane radial limits a.e.; the required omitted SOURCE ball is
DERIVED from an ordinary continuity point outside the closed target disc.
No omitted-ball, boundary-nullity or radial-limit conclusion is an input. -/
theorem target_disc_preimage_cover_ae_finite_plane_radial_limits
    (D : TopologicalSpace.Opens ℂ) (p : DiscCover D) (f : ℂ → ℂ)
    {a b : ℂ} {R : ℝ} (hf : ContinuousAt f a) (ha : f a ∉ closedBall b R)
    (hm : MapsTo f (D : Set ℂ) (ball b R)) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),∃ w : ℂ,
      Tendsto (fun r => (p.projection
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)) radialApproach (𝓝 w) := by
  obtain ⟨δ,hδ,hsep⟩ := target_ball_preimage_omits_source_ball f hf ha
  exact discCover_ae_finite_plane_radial_limits_of_omitted_ball D p a hδ
    (fun z hz => hsep z (hm hz))

end MCWDClassification
