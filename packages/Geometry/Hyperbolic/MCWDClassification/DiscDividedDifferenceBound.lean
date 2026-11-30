module
public import MCWDClassification.DiscDividedDifference

@[expose] public section
open Set Filter Metric Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The bound extends to the diagonal by continuity of the removable extension. -/
theorem norm_discDividedDifference_le_one {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖discDividedDifference f w z‖ ≤ 1 := by
  by_cases hzw : z = w
  · subst z
    have hc := (discDividedDifference_differentiableOn hd hf hw).continuousOn.continuousAt
      (isOpen_ball.mem_nhds hw)
    have hl : Tendsto (fun z => ‖discDividedDifference f w z‖) (𝓝[≠] w)
        (𝓝 ‖discDividedDifference f w w‖) := hc.norm.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)] with z hne hzb
    exact norm_discDividedDifference_le_one_of_ne hd hf hw hzb hne
  · exact norm_discDividedDifference_le_one_of_ne hd hf hw hz hzw

/-- Taking absolute values cannot increase disc distance; used in the
cited proof of the hyperbolic-distortion inequality. -/
theorem disc_distance_norm_le (z w : ℂ) :
    RiemannDynamics.hyperbolicDistDisk (‖z‖ : ℂ) (‖w‖ : ℂ) ≤
      RiemannDynamics.hyperbolicDistDisk z w := by
  unfold RiemannDynamics.hyperbolicDistDisk
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), abs_of_nonneg (norm_nonneg w)]
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply Real.arsinh_le_arsinh.mpr
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le z w) (Real.sqrt_nonneg _)

end MCWDClassification
