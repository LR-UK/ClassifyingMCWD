module
public import MCWDClassification.HyperbolicGeometry

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- A Euclidean lower bound for disc distance, useful when a closed fibre
is separated from a chosen lift. -/
theorem two_arsinh_norm_sub_le_disc_distance {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    2 * Real.arsinh ‖a - b‖ ≤ RiemannDynamics.hyperbolicDistDisk a b := by
  have ha1 := mem_ball_zero_iff.mp ha
  have hb1 := mem_ball_zero_iff.mp hb
  have hA : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hB : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hp : 0 < Real.sqrt ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos hA hB)
  have hle : Real.sqrt ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖,
        mul_le_mul_of_nonneg_left (show 1 - ‖b‖ ^ 2 ≤ 1 by nlinarith) hA.le]
  unfold RiemannDynamics.hyperbolicDistDisk
  apply mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.mpr ?_) (by norm_num)
  apply (le_div_iff₀ hp).2
  nlinarith [norm_nonneg (a - b)]

end MCWDClassification
