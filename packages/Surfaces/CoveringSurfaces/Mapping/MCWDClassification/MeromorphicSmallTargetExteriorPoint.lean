module
public import MCWDClassification.MeromorphicBallComponentInnerBoundary

@[expose] public section
open Set Filter Topology Function Metric MeasureTheory Complex AreaDeficit.Surfaces
open scoped Real Manifold
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Nonconstancy supplies an actual regular point outside every sufficiently
small closed disc around the chosen target centre. Thus the continuity
point used by the cover boundary theorem is ordinary derived geometry,
not an extra radial-limit or innerness assumption. -/
theorem exists_regular_outside_small_target_balls
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {a : ℂ} (ha : AnalyticAt ℂ f.representative a) (b : ℂ) :
    ∃ c : ℂ, AnalyticAt ℂ f.representative c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ R : ℝ, R < ε → f.representative c ∉ closedBall b R := by
  have hex : ∃ c ∈ f.regularSet, f.representative c ≠ b := by
    by_contra h
    push Not at h
    have hab := h a ha
    apply f.not_eventually_const hn a
    filter_upwards [f.isOpen_regularSet.mem_nhds ha] with c hc
    exact (h c hc).trans hab.symm
  obtain ⟨c, hc, hcb⟩ := hex
  refine ⟨c, hc, ‖f.representative c-b‖, norm_pos_iff.mpr (sub_ne_zero.mpr hcb), ?_⟩
  intro R hR hmem
  exact (not_le_of_gt hR) (by simpa only [mem_closedBall, dist_eq_norm] using hmem)

/-- For an ACTUAL nonconstant Fatou map, the exterior continuity point
needed for inner universal-cover compositions exists uniformly for all
sufficiently small target discs. No nonproperness, cluster openness or
valence conclusion is asserted by this boundary lemma. -/
theorem fatou_exists_regular_outside_small_target_balls
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (b : ℂ) :
    ∃ c : ℂ, AnalyticAt ℂ f.representative c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ R : ℝ, R < ε → f.representative c ∉ closedBall b R := by
  exact f.exists_regular_outside_small_target_balls hn
    (f.fatouSet_subset_validOrbitSet hz 0) b

/-- End-to-end inner-boundary step for every sufficiently small target
ball and EVERY actual universal cover of EACH marked regular-preimage
component. Nonconstancy and one actual Fatou point discharge the exterior
continuity point; source frontier convergence and normalized unit-circle
radial values are derived. This does not assert cluster openness or valence. -/
theorem fatou_small_ball_preimage_cover_inner_boundary
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (b : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → R < ε →
      ∀ a : ℂ, a ∈ f.regularPreimage (ball b R) →
      let D : TopologicalSpace.Opens ℂ :=
        ⟨connectedComponentIn (f.regularPreimage (ball b R)) a,
          (f.isOpen_regularPreimage isOpen_ball).connectedComponentIn⟩
      ∀ p : DiscCover D,
        DifferentiableOn ℂ
          (fun v => (f.representative (AreaDeficit.Surfaces.planeExtension
            (fun ζ : unitDisc => (p.projection ζ : ℂ)) v)-b)/(R : ℂ)) (ball 0 1) ∧
        (∀ ζ : unitDisc, ‖(f.representative (p.projection ζ)-b)/(R : ℂ)‖ < 1) ∧
        ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ v : ℂ, ‖v‖ = 1 ∧
          Tendsto (fun r => (f.representative (p.projection
            (MCWDClassification.discRadiusPoint (circleMap 0 1 θ) (by simp) r))-b)/(R : ℂ))
            MCWDClassification.radialApproach (𝓝 v) := by
  obtain ⟨c, hc, ε, hε, houtside⟩ := f.fatou_exists_regular_outside_small_target_balls hn hz b
  refine ⟨ε, hε, ?_⟩
  intro R _hR hR a ha
  dsimp only
  intro p
  obtain ⟨hholo, hunit⟩ := f.ball_preimage_component_normalized_cover_holomorphic ha p
  refine ⟨hholo, hunit, ?_⟩
  filter_upwards [f.ball_preimage_component_cover_ae_circle_boundary ha hc (houtside R hR) p]
    with θ hθ
  obtain ⟨w, v, _hwfront, _hwreg, hvnorm, _hvalue, _hwlim, hvlim⟩ := hθ
  exact ⟨v, hvnorm, hvlim⟩

end WanderingDynamics.PlaneMeromorphicMap
