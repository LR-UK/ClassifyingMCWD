module
public import MCWDClassification.InnerDiscDenseRange
public import MCWDClassification.OmittedBallPlaneDiscCoverExistence
public import MCWDClassification.MeromorphicSmallTargetExteriorPoint

@[expose] public section
open Set Filter Topology Function Metric MeasureTheory Complex AreaDeficit.Surfaces
open scoped Real Manifold
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Actual dense target image for EACH marked bounded-ball preimage
component. Its universal cover is constructed from the omitted source ball
by existing uniformisation. The actual inner lift and its dense range are
proved, not hypotheses. No properness or valence assertion is made. -/
theorem ball_preimage_component_target_subset_closure_image
    (f : PlaneMeromorphicMap) {a b c : ℂ} {R : ℝ}
    (ha : a ∈ f.regularPreimage (ball b R))
    (hc : AnalyticAt ℂ f.representative c)
    (hout : f.representative c ∉ closedBall b R) :
    ball b R ⊆ closure (f.representative ''
      connectedComponentIn (f.regularPreimage (ball b R)) a) := by
  let D : TopologicalSpace.Opens ℂ :=
    ⟨connectedComponentIn (f.regularPreimage (ball b R)) a,
      (f.isOpen_regularPreimage isOpen_ball).connectedComponentIn⟩
  let : ConnectedSpace D := Subtype.connectedSpace (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨δ, hδ, hsep⟩ := target_ball_preimage_omits_source_ball
    f.representative hc.continuousAt hout
  obtain ⟨p⟩ := nonempty_discCover_of_plane_omitted_ball D c hδ
    (fun w hw => hsep w (connectedComponentIn_subset _ _ hw).2)
  let P := planeExtension (fun ζ : unitDisc => (p.projection ζ : ℂ))
  let G : ℂ → ℂ := fun z => (f.representative (P z)-b)/(R : ℂ)
  have hGat (ζ : unitDisc) : G ζ = (f.representative (p.projection ζ)-b)/(R : ℂ) := by
    dsimp [G, P]
    rw [planeExtension_coe]
  obtain ⟨hGholo, hGunit⟩ := f.ball_preimage_component_normalized_cover_holomorphic ha p
  have hGbound : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ < 1 := by
    intro z hz
    rw [hGat ⟨z,hz⟩]
    exact hGunit ⟨z,hz⟩
  have hGinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ w : ℂ,
      ‖w‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => G ((r : ℂ)*circleMap 0 1 θ))
        radialApproach (𝓝 w) := by
    filter_upwards [f.ball_preimage_component_cover_ae_circle_boundary ha hc hout p] with θ hθ
    obtain ⟨w, v, _hw, _hwreg, hv, _hvalue, _hlim, hvlim⟩ := hθ
    refine ⟨v, hv, hvlim.congr' (Eventually.of_forall fun r => ?_)⟩
    exact (hGat (discRadiusPoint (circleMap 0 1 θ) (by simp) r)).symm
  have hR : 0 < R := (dist_nonneg : 0 ≤ dist (f.representative a) b).trans_lt ha.2
  intro v hv
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hanorm : ‖(v-b)/(R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_one hR]
    simpa only [mem_ball, dist_eq_norm] using hv
  obtain ⟨z, hz, hclose⟩ := inner_disc_map_values_approximate_every_disc_point
    G hGholo hGbound hGinner ((v-b)/(R : ℂ)) hanorm (ε/R) (div_pos hε hR)
  let ζ : unitDisc := ⟨z,hz⟩
  have heq : G z-(v-b)/(R : ℂ) = (f.representative (p.projection ζ)-v)/(R : ℂ) := by
    rw [show G z = (f.representative (p.projection ζ)-b)/(R : ℂ) from hGat ζ]
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hclose
  exact ⟨f.representative (p.projection ζ), ⟨p.projection ζ, (p.projection ζ).property, rfl⟩,
    by
      rw [dist_eq_norm, norm_sub_rev]
      exact (div_lt_div_iff_of_pos_right hR).mp hclose⟩

/-- The same actual component-density conclusion with exterior continuity
data derived uniformly from a nonconstant actual Fatou map. -/
theorem fatou_small_ball_preimage_component_target_dense
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (b : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → R < ε →
      ∀ a : ℂ, a ∈ f.regularPreimage (ball b R) →
      ball b R ⊆ closure (f.representative ''
        connectedComponentIn (f.regularPreimage (ball b R)) a) := by
  obtain ⟨c,hc,ε,hε,hout⟩ := f.fatou_exists_regular_outside_small_target_balls hn hz b
  exact ⟨ε,hε,fun R _hR hR a ha =>
    f.ball_preimage_component_target_subset_closure_image ha hc (hout R hR)⟩

end WanderingDynamics.PlaneMeromorphicMap
