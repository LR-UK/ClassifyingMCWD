module
public import MCWDClassification.Section5DiscFatouAdapters

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real
noncomputable section
namespace MCWDClassification

/-- The bounded harmonic uniqueness step in Tsuji's omitted-set potential
argument, with the original radial filter and angle measure retained. -/
theorem bounded_harmonic_eq_zero_of_radial_zero_ae
    (u : ℂ → ℝ) (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ M)
    (hzero : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),
      Tendsto (fun r : Ico (0 : ℝ) 1 => u ((r : ℂ)*circleMap 0 1 θ)) radialApproach (𝓝 0)) :
    ∀ z ∈ ball (0 : ℂ) 1, u z = 0 := by
  let : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have : NeBot radialApproach := by rw [radialApproach_eq_atTop]; infer_instance
  obtain ⟨ψ, _hψ, hlim, hrep⟩ := bounded_harmonic_radial_limits_and_poisson u hu M hM hbound
  have hψzero : (fun θ : ℝ => ψ (circleMap 0 1 θ)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) (2*π))] 0 := by
    filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) (2*π)) hlim, hzero]
      with θ hθ hθzero
    exact tendsto_nhds_unique (hθ.comp tendsto_radius_coe_nhdsLT_one) hθzero
  intro z hz
  rw [hrep z hz]
  unfold TJK.Harmonic.poisson' Real.circleAverage
  simp only [smul_eq_mul]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have heq : (fun θ : ℝ => poissonKernel 0 z (circleMap 0 1 θ)*ψ (circleMap 0 1 θ)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) (2*π))] 0 := hψzero.mono (fun θ hθ => by simp [hθ])
  rw [integral_congr_ae heq]
  simp

end MCWDClassification
