module
public import MCWDClassification.OmittedBallDiscFiniteRadialLimits
public import MCWDClassification.Section5DiscFatouAdapters
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex MeasureTheory AreaDeficit.Surfaces
open scoped Topology Real ENNReal Manifold
namespace MCWDClassification

/-- Apply the new single-exceptional-point finite radial-limit theorem
to an ACTUAL universal covering of an open plane domain omitting a ball.
The ambient holomorphic map and the author's exact radius filter are
constructed from the covering, not supplied as extra analytic data.
Frontier identification and inner-lift composition remain separate. -/
theorem discCover_ae_finite_plane_radial_limits_of_omitted_ball
    (D : TopologicalSpace.Opens ℂ) (p : DiscCover D)
    (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ w ∈ (D : Set ℂ),δ ≤ ‖w-a‖) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),∃ w : ℂ,
      Tendsto (fun r => (p.projection
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)) radialApproach (𝓝 w) := by
  let P := planeExtension (fun z : unitDisc => (p.projection z : ℂ))
  have hP : DifferentiableOn ℂ P (ball 0 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val D).comp p.holomorphic)
  have hPsep : ∀ z ∈ ball (0 : ℂ) 1,δ ≤ ‖P z-a‖ := by
    intro z hz
    rw [show P z = (p.projection ⟨z,hz⟩ : ℂ) from planeExtension_coe _ ⟨z,hz⟩]
    exact hsep _ (p.projection ⟨z,hz⟩).property
  filter_upwards [omitted_ball_holomorphic_disc_finite_radial_limits_ae P hP a hδ hPsep]
    with θ hθ
  obtain ⟨w,hw⟩ := hθ
  refine ⟨w,?_⟩
  have hh := hw.comp tendsto_radius_coe_nhdsLT_one
  have heq : (fun r : Ico (0 : ℝ) 1 => P ((r : ℂ)*circleMap 0 1 θ)) =
      (fun r => (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)) := by
    funext r
    exact planeExtension_coe _ (discRadiusPoint (circleMap 0 1 θ) (by simp) r)
  simpa only [Function.comp_def,heq] using hh

end MCWDClassification
