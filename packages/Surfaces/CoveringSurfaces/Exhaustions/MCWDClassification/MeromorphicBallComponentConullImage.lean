module
public import MCWDClassification.InnerDiscConullRange
public import MCWDClassification.MeromorphicBallComponentDenseImage
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
open Set Filter Topology Function Metric MeasureTheory Complex AreaDeficit.Surfaces
open scoped Real Manifold
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Actual conull target image for EACH marked bounded-ball regular
preimage component. Its cover, inner lift and conull normalized range are
derived; ordinary affine Haar transport returns to the SAME physical
ball/component. No range, valence or area-infinity assertion is an input. -/
theorem ball_preimage_component_omitted_target_has_area_zero
    (f : PlaneMeromorphicMap) {a b c : ℂ} {R : ℝ}
    (ha : a ∈ f.regularPreimage (ball b R))
    (hc : AnalyticAt ℂ f.representative c)
    (hout : f.representative c ∉ closedBall b R) :
    volume (ball b R \ f.representative ''
      connectedComponentIn (f.regularPreimage (ball b R)) a) = 0 := by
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
  have hzero := inner_disc_map_omitted_set_has_area_zero G hGholo hGbound hGinner
  let N : ℂ → ℂ := fun w => (w-b)/(R : ℂ)
  have hN : Measure.QuasiMeasurePreserving N (volume : Measure ℂ) volume := by
    have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) (inv_ne_zero hR.ne')).comp
      (measurePreserving_sub_right (volume : Measure ℂ) b).quasiMeasurePreserving
    simpa only [N, Function.comp_def, Complex.real_smul, Complex.ofReal_inv,
      div_eq_mul_inv, mul_comm] using hh
  have hsub : ball b R \ f.representative '' (D : Set ℂ) ⊆
      N ⁻¹' (ball (0 : ℂ) 1 \ G '' ball 0 1) := by
    intro w hw
    refine ⟨?_,?_⟩
    · apply mem_ball_zero_iff.mpr
      change ‖(w-b)/(R : ℂ)‖ < 1
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,div_lt_one hR]
      simpa only [mem_ball,dist_eq_norm] using hw.1
    · rintro ⟨v,hv,hGv⟩
      apply hw.2
      let ζ : unitDisc := ⟨v,hv⟩
      refine ⟨p.projection ζ,(p.projection ζ).property,?_⟩
      have he : (f.representative (p.projection ζ)-b)/(R : ℂ) = (w-b)/(R : ℂ) :=
        (hGat ζ).symm.trans hGv
      have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      field_simp [hRc] at he
      linear_combination he
  exact measure_mono_null hsub (hN.preimage_null hzero)

/-- Conull target-image statement retaining an ACTUAL regular-preimage
component witness for almost every point of the SAME physical target ball.
This is one preimage only, not an infinite-valence conclusion. -/
theorem ball_preimage_component_ae_target_has_preimage
    (f : PlaneMeromorphicMap) {a b c : ℂ} {R : ℝ}
    (ha : a ∈ f.regularPreimage (ball b R))
    (hc : AnalyticAt ℂ f.representative c)
    (hout : f.representative c ∉ closedBall b R) :
    ∀ᵐ w : ℂ ∂volume.restrict (ball b R), ∃ x ∈
      connectedComponentIn (f.regularPreimage (ball b R)) a, f.representative x = w := by
  have hzero := f.ball_preimage_component_omitted_target_has_area_zero ha hc hout
  have hnot : ∀ᵐ w : ℂ ∂volume, w ∉ ball b R \ f.representative ''
      connectedComponentIn (f.regularPreimage (ball b R)) a := by
    apply ae_iff.mpr
    convert hzero using 1
    congr 1
    ext w
    exact not_not
  filter_upwards [ae_restrict_of_ae (s := ball b R) hnot,
    self_mem_ae_restrict isOpen_ball.measurableSet] with w hnot hw
  have him : w ∈ f.representative '' connectedComponentIn (f.regularPreimage (ball b R)) a := by
    by_contra h
    exact hnot ⟨hw,h⟩
  exact him

/-- The actual small-disc conull-component family for a nonconstant
Fatou map, with the exterior regular point derived rather than supplied. -/
theorem fatou_small_ball_preimage_component_target_conull
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (b : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → R < ε →
      ∀ a : ℂ, a ∈ f.regularPreimage (ball b R) →
      volume (ball b R \ f.representative ''
        connectedComponentIn (f.regularPreimage (ball b R)) a) = 0 := by
  obtain ⟨c,hc,ε,hε,hout⟩ := f.fatou_exists_regular_outside_small_target_balls hn hz b
  exact ⟨ε,hε,fun R _hR hR a ha =>
    f.ball_preimage_component_omitted_target_has_area_zero ha hc (hout R hR)⟩

end WanderingDynamics.PlaneMeromorphicMap
