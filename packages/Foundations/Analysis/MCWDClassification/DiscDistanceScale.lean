module
public import MCWDClassification.HyperbolicGeometry
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Denominator in the RiemannDynamics disc-distance formula. -/
def discDistanceDenominator (a z : ℂ) : ℝ :=
  Real.sqrt ((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2))

/-- Continuous diagonal extension of hyperbolic distance divided by Euclidean
distance. The extended divided difference also handles critical images. -/
def discDistanceScale (a z : ℂ) : ℝ :=
  2 * dslope Real.arsinh 0 (‖z - a‖ / discDistanceDenominator a z) /
    discDistanceDenominator a z

theorem discDistanceDenominator_self {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    discDistanceDenominator a a = 1 - ‖a‖ ^ 2 := by
  have hn : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hp : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  unfold discDistanceDenominator
  rw [← pow_two, Real.sqrt_sq hp]

/-- Factorisation valid also on the diagonal, where the norm vanishes. -/
theorem disc_distance_eq_scale_mul (a z : ℂ) :
    RiemannDynamics.hyperbolicDistDisk a z = discDistanceScale a z * ‖z - a‖ := by
  have h := sub_smul_dslope Real.arsinh 0 (‖z - a‖ / discDistanceDenominator a z)
  simp only [sub_zero, smul_eq_mul, Real.arsinh_zero] at h
  unfold RiemannDynamics.hyperbolicDistDisk
  rw [norm_sub_rev a z]
  change 2 * Real.arsinh (‖z - a‖ / discDistanceDenominator a z) = _
  rw [← h]
  unfold discDistanceScale
  ring

/-- The diagonal value is exactly the previously used disc density. -/
theorem discDistanceScale_self {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    discDistanceScale a a = AreaDeficit.discDensity a := by
  unfold discDistanceScale
  rw [discDistanceDenominator_self ha]
  simp only [sub_self, norm_zero, zero_div, dslope_same]
  rw [(Real.hasDerivAt_arsinh 0).deriv]
  simp [AreaDeficit.discDensity, AreaDeficit.discDenom, Complex.normSq_eq_norm_sq]

/-- Continuity of the diagonal extension needs only positivity of the disc
denominator and differentiability of arsinh at zero. -/
theorem discDistanceScale_continuousAt {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousAt (discDistanceScale a) a := by
  have hd : ContinuousAt (discDistanceDenominator a) a := by
    unfold discDistanceDenominator
    fun_prop
  have hn : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hp : discDistanceDenominator a a ≠ 0 := by
    rw [discDistanceDenominator_self ha]
    nlinarith [norm_nonneg a]
  have hi : ContinuousAt (fun z : ℂ => ‖z - a‖ / discDistanceDenominator a z) a :=
    (continuousAt_id.sub continuousAt_const).norm.div hd hp
  have hs : ContinuousAt (fun z : ℂ => dslope Real.arsinh 0
      (‖z - a‖ / discDistanceDenominator a z)) a := by
    have hc : ContinuousAt (dslope Real.arsinh 0) 0 :=
      continuousAt_dslope_same.mpr (Real.hasDerivAt_arsinh 0).differentiableAt
    have hz : ‖a - a‖ / discDistanceDenominator a a = 0 := by simp
    have hc' : ContinuousAt (dslope Real.arsinh 0)
        (‖a - a‖ / discDistanceDenominator a a) := hz.symm ▸ hc
    exact ContinuousAt.comp (f := fun z : ℂ => ‖z - a‖ / discDistanceDenominator a z) hc' hi
  exact (continuousAt_const.mul hs).div hd hp

/-- Infinitesimal hyperbolic distance agrees with the disc density. -/
theorem tendsto_disc_distance_div_norm {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    Tendsto (fun z : ℂ => RiemannDynamics.hyperbolicDistDisk a z / ‖z - a‖)
      (𝓝[≠] a) (𝓝 (AreaDeficit.discDensity a)) := by
  have h : Tendsto (discDistanceScale a) (𝓝[≠] a) (𝓝 (discDistanceScale a a)) :=
    (discDistanceScale_continuousAt ha).tendsto.mono_left nhdsWithin_le_nhds
  rw [discDistanceScale_self ha] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  rw [disc_distance_eq_scale_mul, mul_div_cancel_right₀ _ hn]

end MCWDClassification


