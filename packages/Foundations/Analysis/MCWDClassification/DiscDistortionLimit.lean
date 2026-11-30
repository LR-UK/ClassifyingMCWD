module
public import MCWDClassification.DiscDistanceScale

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The distance-limit definition of distortion in disc coordinates.
The proof does not exclude critical points or locally constant maps. -/
theorem tendsto_disc_distance_ratio {f : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hfa : f a ∈ ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℂ f a) :
    Tendsto (fun z : ℂ => RiemannDynamics.hyperbolicDistDisk (f a) (f z) /
      RiemannDynamics.hyperbolicDistDisk a z) (𝓝[≠] a)
      (𝓝 (AreaDeficit.discDensity (f a) * ‖deriv f a‖ / AreaDeficit.discDensity a)) := by
  have hs : Tendsto (fun z => discDistanceScale (f a) (f z)) (𝓝 a)
      (𝓝 (AreaDeficit.discDensity (f a))) := by
    have h := ((discDistanceScale_continuousAt hfa).comp hf.continuousAt).tendsto
    change Tendsto (fun z => discDistanceScale (f a) (f z)) (𝓝 a)
      (𝓝 (discDistanceScale (f a) (f a))) at h
    rw [discDistanceScale_self hfa] at h
    exact h
  have hd : Tendsto (discDistanceScale a) (𝓝 a) (𝓝 (AreaDeficit.discDensity a)) := by
    simpa only [discDistanceScale_self ha] using (discDistanceScale_continuousAt ha).tendsto
  have hn : Tendsto (fun z => ‖dslope f a z‖) (𝓝 a) (𝓝 ‖deriv f a‖) := by
    simpa only [dslope_same] using (continuousAt_dslope_same.mpr hf).norm.tendsto
  have hlim := (hs.mul hn).div hd
    (ne_of_gt (AreaDeficit.discDensity_pos (mem_ball_zero_iff.mp ha)))
  have hlim' : Tendsto (fun z => discDistanceScale (f a) (f z) * ‖dslope f a z‖ /
      discDistanceScale a z) (𝓝[≠] a)
      (𝓝 (AreaDeficit.discDensity (f a) * ‖deriv f a‖ / AreaDeficit.discDensity a)) :=
    hlim.mono_left nhdsWithin_le_nhds
  apply hlim'.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have hnorm := congrArg norm (sub_smul_dslope f a z)
  simp only [smul_eq_mul, norm_mul] at hnorm
  rw [disc_distance_eq_scale_mul, disc_distance_eq_scale_mul, ← hnorm]
  rw [show discDistanceScale (f a) (f z) * (‖z - a‖ * ‖dslope f a z‖) =
      (discDistanceScale (f a) (f z) * ‖dslope f a z‖) * ‖z - a‖ by ring,
    mul_div_mul_right _ _ hne]

end MCWDClassification

