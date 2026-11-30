module
public import MCWDClassification.DiscCoverFiniteRadialFrontier
public import MCWDClassification.TargetDiscPreimageCoverFiniteRadialLimits
public import MCWDClassification.MeromorphicBallComponentBoundary

@[expose] public section
open Set Filter Topology Function Metric MeasureTheory Complex AreaDeficit.Surfaces
open scoped Real Manifold
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- On the SAME actual regular-preimage component, finite radial limits
of its universal cover lie on its frontier, and the normalized meromorphic
composition has unit-circle radial values almost everywhere. The source
ball omitted by the cover is derived from an ordinary outside-target
continuity point. Neither frontier convergence nor innerness is assumed. -/
theorem ball_preimage_component_cover_ae_circle_boundary
    (f : PlaneMeromorphicMap) {a b c : ℂ} {R : ℝ}
    (ha : a ∈ f.regularPreimage (ball b R))
    (hc : AnalyticAt ℂ f.representative c)
    (hout : f.representative c ∉ closedBall b R) :
    let D : TopologicalSpace.Opens ℂ :=
      ⟨connectedComponentIn (f.regularPreimage (ball b R)) a,
        (f.isOpen_regularPreimage isOpen_ball).connectedComponentIn⟩
    ∀ p : DiscCover D,
      ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ w v : ℂ,
        w ∈ frontier (D : Set ℂ) ∧ AnalyticAt ℂ f.representative w ∧
        ‖v‖ = 1 ∧ v = (f.representative w-b)/(R : ℂ) ∧
        Tendsto (fun r => (p.projection
          (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)) radialApproach (𝓝 w) ∧
        Tendsto (fun r => (f.representative (p.projection
          (discRadiusPoint (circleMap 0 1 θ) (by simp) r))-b)/(R : ℂ))
          radialApproach (𝓝 v) := by
  dsimp only
  intro p
  let D : TopologicalSpace.Opens ℂ :=
    ⟨connectedComponentIn (f.regularPreimage (ball b R)) a,
      (f.isOpen_regularPreimage isOpen_ball).connectedComponentIn⟩
  have hR : 0 < R := (dist_nonneg : 0 ≤ dist (f.representative a) b).trans_lt ha.2
  have hm : MapsTo f.representative (D : Set ℂ) (ball b R) := by
    intro z hz
    exact (connectedComponentIn_subset _ _ hz).2
  filter_upwards [target_disc_preimage_cover_ae_finite_plane_radial_limits
    D p f.representative hc.continuousAt hout hm] with θ hθ
  obtain ⟨w, hw⟩ := hθ
  have hwfront := discCover_finite_radial_limit_mem_frontier D p
    (circleMap 0 1 θ) (by simp) w hw
  obtain ⟨hwreg, hwcircle⟩ := f.ball_preimage_component_frontier_regular_circle ha hwfront
  refine ⟨w, (f.representative w-b)/(R : ℂ), hwfront, hwreg, ?_, rfl, hw, ?_⟩
  · rw [norm_div, hwcircle, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      div_self hR.ne']
  · exact ((hwreg.continuousAt.tendsto.comp hw).sub_const b).div_const (R : ℂ)

/-- The actual normalized cover composition is holomorphic and takes the
unit disc into itself. This is the analytic part of the inner lift above;
it uses only the defining regular-preimage component, not boundary data. -/
theorem ball_preimage_component_normalized_cover_holomorphic
    (f : PlaneMeromorphicMap) {a b : ℂ} {R : ℝ}
    (ha : a ∈ f.regularPreimage (ball b R)) :
    let D : TopologicalSpace.Opens ℂ :=
      ⟨connectedComponentIn (f.regularPreimage (ball b R)) a,
        (f.isOpen_regularPreimage isOpen_ball).connectedComponentIn⟩
    ∀ p : DiscCover D,
      DifferentiableOn ℂ
        (fun z => (f.representative (planeExtension
          (fun ζ : unitDisc => (p.projection ζ : ℂ)) z)-b)/(R : ℂ)) (ball 0 1) ∧
      ∀ ζ : unitDisc, ‖(f.representative (p.projection ζ)-b)/(R : ℂ)‖ < 1 := by
  dsimp only
  intro p
  let D : TopologicalSpace.Opens ℂ :=
    ⟨connectedComponentIn (f.regularPreimage (ball b R)) a,
      (f.isOpen_regularPreimage isOpen_ball).connectedComponentIn⟩
  let P := planeExtension (fun ζ : unitDisc => (p.projection ζ : ℂ))
  have hP : DifferentiableOn ℂ P (ball 0 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val D).comp p.holomorphic)
  have hPD : MapsTo P (ball 0 1) (D : Set ℂ) := by
    intro z hz
    rw [show P z = (p.projection ⟨z,hz⟩ : ℂ) from planeExtension_coe _ ⟨z,hz⟩]
    exact (p.projection ⟨z,hz⟩).property
  have hfD : DifferentiableOn ℂ f.representative (D : Set ℂ) :=
    f.analyticOnNhd_regularSet.differentiableOn.mono
      (fun z hz => (connectedComponentIn_subset _ _ hz).1)
  refine ⟨((hfD.comp hP hPD).sub_const b).div_const _, ?_⟩
  intro ζ
  have hm := (connectedComponentIn_subset _ _ (p.projection ζ).property).2
  have hR : 0 < R := (dist_nonneg : 0 ≤ dist (f.representative a) b).trans_lt ha.2
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_one hR]
  simpa only [mem_preimage, mem_ball, dist_eq_norm] using hm

end WanderingDynamics.PlaneMeromorphicMap
