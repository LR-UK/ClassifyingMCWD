module
public import MCWDClassification.DiscAutomorphismTopology
public import BoundedWanderingDomains.Surfaces.UniformDiscAvoidance
public import Mathlib.Analysis.Complex.BorelCaratheodory

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Uniform bound for all holomorphic full-disc coordinates normalised at
zero and with the same lower imaginary boundary. This is a direct reuse
of Mathlib's Borel-Carathéodory estimate. -/
theorem prop52_normalized_coordinate_norm_bound
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (hzero : f 0 = 0)
    (hlower : ∀ z ∈ ball (0 : ℂ) 1, -1 ≤ (f z).im)
    {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖f z‖ ≤ 2 * ‖z‖ / (1 - ‖z‖) := by
  have hRe : MapsTo (fun w => Complex.I * f w) (ball (0 : ℂ) 1) {w | w.re ≤ 1} := by
    intro w hw
    simp only [mem_ofPred_eq, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    linarith [hlower w hw]
  have h := Complex.borelCaratheodory_zero (by norm_num : (0 : ℝ) < 1)
    (hf.const_mul Complex.I) hRe zero_lt_one hz (by rw [hzero, mul_zero])
  simpa only [norm_mul, Complex.norm_I, one_mul, mul_one] using h

/-- Evaluation at points tending to zero tends to zero uniformly over the
entire normalised coordinate family. No kernel-convergence assumption is
needed for this first small-period step of Proposition 5.2. -/
theorem prop52_normalized_coordinates_tendsto_at_moving_zero
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (hzero : ∀ n, f n 0 = 0)
    (hlower : ∀ n z, z ∈ ball (0 : ℂ) 1 → -1 ≤ (f n z).im)
    (a : ℕ → ℂ) (ha : ∀ n, a n ∈ ball (0 : ℂ) 1)
    (hat : Tendsto a atTop (𝓝 0)) : Tendsto (fun n => f n (a n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by simpa using hat.norm
  have hbound : Tendsto (fun n => 2 * ‖a n‖ / (1 - ‖a n‖)) atTop (𝓝 0) := by
    have H := ((tendsto_const_nhds (x := (2 : ℝ))).mul hn).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hn) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change Tendsto (fun n => 2 * ‖a n‖ / (1 - ‖a n‖)) atTop (𝓝 (2 * 0 / (1 - 0))) at H
    simpa only [mul_zero, sub_zero, zero_div] using H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    prop52_normalized_coordinate_norm_bound (f n) (hf n) (hzero n) (hlower n) (ha n)) hbound

/-- Periods of any correctly normalised full-disc coordinate family tend
to zero when the underlying deck transformations tend to identity. The
coordinate family itself need not be assumed to converge. -/
theorem prop52_normalized_full_disc_periods_tendsto_zero
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (hzero : ∀ n, f n 0 = 0)
    (hlower : ∀ n z, z ∈ ball (0 : ℂ) 1 → -1 ≤ (f n z).im)
    (γ : ℕ → DiscAut) (hγ : Tendsto γ atTop (𝓝 1))
    (t : ℕ → ℝ)
    (hshift : ∀ n, f n ((γ n).val discZero : ℂ) = (t n : ℂ)) :
    Tendsto t atTop (𝓝 0) := by
  have hγzero : Tendsto (fun n => ((γ n).val discZero : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h := continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_discAut_eval discZero).continuousAt.tendsto.comp hγ)
    simpa [Function.comp_def, discZero] using h
  have hm := prop52_normalized_coordinates_tendsto_at_moving_zero f hf hzero hlower
    (fun n => ((γ n).val discZero : ℂ)) (fun n => ((γ n).val discZero).property) hγzero
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hm
  simpa only [Function.comp_def, hshift, Complex.ofReal_re, Complex.zero_re] using hr

end MCWDClassification