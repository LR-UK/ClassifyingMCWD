module
public import MCWDClassification.Section5BoundaryPeaks
public import MCWDClassification.Section5BoundaryMeanRigidity
public import MCWDClassification.Section5DiscFatouAdapters
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory
open scoped Topology Real ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- A positive-real-part peak and its Poisson mean bound the mass of one
boundary value on every angular period. The boundary function need only
represent the actual radial limits; no measurability is assumed for its fibres. -/
theorem boundary_value_measure_le_peak_mean
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hzero : f 0 = 0)
    (ψ : ℂ → ℂ)
    (hlim : ∀ᵐ θ : ℝ, Tendsto (fun r : ℝ => f (r * circleMap 0 1 θ))
      (𝓝[<] 1) (𝓝 (ψ (circleMap 0 1 θ))))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (volume.restrict (Ioc t (t + 2 * π))) {θ : ℝ | ψ (circleMap 0 1 θ) = ξ} ≤
      ENNReal.ofReal ((2 * π) * (1 - r)) := by
  let Q := fun z => discBoundaryPeak r ξ (f z)
  have hQ : DifferentiableOn ℂ Q (ball 0 1) := by
    intro z hz
    exact ((analyticAt_discBoundaryPeak hr hr1 hξ (hbound z hz)).comp
      (hf.analyticOnNhd isOpen_ball z hz)).differentiableWithinAt
  have hQbound : ∀ z ∈ ball (0 : ℂ) 1, ‖Q z‖ ≤ 1 :=
    fun z hz => norm_discBoundaryPeak_le_one hr hr1 hξ (hbound z hz)
  obtain ⟨Φ, hΦ, _, hΦlim, hmean⟩ :=
    bounded_holomorphic_radial_boundary_and_mean Q hQ 1 zero_le_one hQbound
  let u : ℝ → ℝ := fun θ => (Φ (circleMap 0 1 θ)).re
  have hΦre : CircleIntegrable (fun ζ => (Φ ζ).re) 0 1 :=
    ⟨Complex.reCLM.integrable_comp hΦ.1, Complex.reCLM.integrable_comp hΦ.2⟩
  have hp : Periodic u (2 * π) := (periodic_circleMap 0 1).comp (fun ζ => (Φ ζ).re)
  let μ := volume.restrict (Ioc t (t + 2 * π))
  have hu : Integrable u μ :=
    (hp.intervalIntegrable₀ (ne_of_gt Real.two_pi_pos) hΦre t (t + 2 * π)).1
  have hgood : ∀ᵐ θ : ℝ, 0 ≤ u θ ∧ (ψ (circleMap 0 1 θ) = ξ → 1 ≤ u θ) := by
    filter_upwards [hlim, hΦlim] with θ hθ hΦθ
    have hn := norm_radial_limit_le hbound hθ
    have hpeak := (analyticAt_discBoundaryPeak hr hr1 hξ hn).continuousAt.tendsto.comp hθ
    have heq := tendsto_nhds_unique hΦθ hpeak
    change Φ (circleMap 0 1 θ) = discBoundaryPeak r ξ (ψ (circleMap 0 1 θ)) at heq
    constructor
    · change 0 ≤ (Φ (circleMap 0 1 θ)).re
      rw [heq]
      exact discBoundaryPeak_re_nonneg hr hr1 hξ hn
    · intro hψ
      change 1 ≤ (Φ (circleMap 0 1 θ)).re
      rw [heq, hψ, discBoundaryPeak_at_boundary hr1 hξ]
      simp
  have hint : ∫ θ, u θ ∂μ = (2 * π) * (1 - r) := by
    change (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, u θ) =
      (discBoundaryPeak r ξ (f 0)).re at hmean
    rw [hzero, discBoundaryPeak_at_zero, Complex.ofReal_re] at hmean
    calc
      (∫ θ, u θ ∂μ) = ∫ θ in t..t + 2 * π, u θ :=
        (intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos])).symm
      _ = ∫ θ in (0 : ℝ)..2 * π, u θ := by
        simpa only [zero_add] using hp.intervalIntegral_add_eq t 0
      _ = (2 * π) * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, u θ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt Real.two_pi_pos), one_mul]
      _ = (2 * π) * (1 - r) := by rw [hmean]
  have hsub : {θ : ℝ | ψ (circleMap 0 1 θ) = ξ} ≤ᵐ[μ] {θ : ℝ | 1 ≤ u θ} := by
    filter_upwards [ae_restrict_of_ae hgood] with θ hθ
    exact hθ.2
  calc
    μ {θ : ℝ | ψ (circleMap 0 1 θ) = ξ} ≤ μ {θ : ℝ | 1 ≤ u θ} := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (∫ θ, u θ ∂μ) :=
      hu.measure_le_integral (ae_restrict_of_ae (hgood.mono (fun _ h => h.1))) (fun _ h => h)
    _ = ENNReal.ofReal ((2 * π) * (1 - r)) := by rw [hint]

/-- Boundary points have null radial preimages for a holomorphic disc map
fixing the origin. This includes every actual radius-filter limit, so it
can be applied directly to the preferred inner limits of Theorem 5.5. -/
theorem bounded_disc_map_radial_limits_avoid_boundary_point_ae
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hzero : f 0 = 0)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∀ᵐ θ : ℝ, ∀ w : ℂ,
      Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ) * circleMap 0 1 θ))
        radialApproach (𝓝 w) → w ≠ ξ := by
  let : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  let : NeBot radialApproach := by rw [radialApproach_eq_atTop]; infer_instance
  obtain ⟨ψ, _, _, hlim, _⟩ :=
    bounded_holomorphic_radial_boundary_and_mean f hf 1 zero_le_one hbound
  have hwindow (t : ℝ) :
      (volume.restrict (Ioc t (t + 2 * π))) {θ : ℝ | ψ (circleMap 0 1 θ) = ξ} = 0 := by
    have hcont : Continuous (fun r : ℝ => ENNReal.ofReal ((2 * π) * (1 - r))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hz : Tendsto (fun r : ℝ => ENNReal.ofReal ((2 * π) * (1 - r)))
        (𝓝[<] 1) (𝓝 0) := by
      simpa only [sub_self, mul_zero, ENNReal.ofReal_zero] using
        (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ r : ℝ in 𝓝[<] 1,
        (volume.restrict (Ioc t (t + 2 * π))) {θ : ℝ | ψ (circleMap 0 1 θ) = ξ} ≤
          ENNReal.ofReal ((2 * π) * (1 - r)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact boundary_value_measure_le_peak_mean f hf hbound hzero ψ hlim hξ hr.1.le hr.2 t
    exact le_antisymm (ge_of_tendsto hz hle) bot_le
  have hall (n : ℤ) : ∀ᵐ θ : ℝ ∂volume.restrict
      (Ioc (n • (2 * π)) ((n + 1) • (2 * π))), ψ (circleMap 0 1 θ) ≠ ξ := by
    rw [ae_iff]
    simpa only [not_not, add_zsmul, one_zsmul] using hwindow (n • (2 * π))
  have hfull : ∀ᵐ θ : ℝ, ψ (circleMap 0 1 θ) ≠ ξ := by
    have h : ∀ᵐ θ : ℝ ∂volume.restrict
        (⋃ n : ℤ, Ioc (n • (2 * π)) ((n + 1) • (2 * π))), ψ (circleMap 0 1 θ) ≠ ξ :=
      (ae_restrict_iUnion_iff _ _).mpr hall
    simpa only [iUnion_Ioc_zsmul Real.two_pi_pos, Measure.restrict_univ] using h
  filter_upwards [hlim, hfull] with θ hθ hneq
  intro w hw heq
  have huniq := tendsto_nhds_unique hw (hθ.comp tendsto_radius_coe_nhdsLT_one)
  exact hneq (huniq.symm.trans heq)

end MCWDClassification
