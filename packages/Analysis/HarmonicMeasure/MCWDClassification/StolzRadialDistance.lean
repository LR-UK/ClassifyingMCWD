module
public import MCWDClassification.DiscDistanceBounds

@[expose] public section
open Set Metric AreaDeficit.Surfaces
namespace MCWDClassification

/-- The point on the radius to ζ with the same Euclidean modulus as z. -/
noncomputable def discRadialPoint (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : unitDisc) : unitDisc :=
  ⟨(‖(z : ℂ)‖ : ℂ) * ζ, by
    apply mem_ball_zero_iff.mpr
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (z : ℂ)), hζ, mul_one] using
      (mem_ball_zero_iff.mp z.property)⟩

@[simp] theorem norm_discRadialPoint (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : unitDisc) :
    ‖(discRadialPoint ζ hζ z : ℂ)‖ = ‖(z : ℂ)‖ := by
  simp only [discRadialPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg (z : ℂ)), hζ, mul_one]

/-- The disc distance formula gives a uniform bound for equal-radius
points whose Euclidean separation is controlled by distance to the circle. -/
theorem disc_distance_le_of_equal_norm
    (z w : unitDisc) (A : ℝ) (hA : 0 ≤ A)
    (hn : ‖(w : ℂ)‖ = ‖(z : ℂ)‖)
    (hzw : ‖(z : ℂ) - (w : ℂ)‖ ≤ A * (1 - ‖(z : ℂ)‖)) :
    RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) ≤ 2 * Real.arsinh A := by
  have hz := mem_ball_zero_iff.mp z.property
  have hpos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  have hden : Real.sqrt ((1 - ‖(z : ℂ)‖ ^ 2) * (1 - ‖(w : ℂ)‖ ^ 2)) =
      1 - ‖(z : ℂ)‖ ^ 2 := by
    rw [hn, ← pow_two, Real.sqrt_sq hpos.le]
  unfold RiemannDynamics.hyperbolicDistDisk
  rw [hden]
  apply mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.mpr ?_) (by norm_num)
  apply (div_le_iff₀ hpos).mpr
  have hb : 1 - ‖(z : ℂ)‖ ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
    nlinarith [norm_nonneg (z : ℂ)]
  exact hzw.trans (mul_le_mul_of_nonneg_left hb hA)

/-- A Stolz-region bound gives a uniform hyperbolic distance to the radius
ending at ζ. This is the estimate used in Proposition 5.4. -/
theorem disc_distance_to_radialPoint_le
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : unitDisc)
    (C : ℝ) (hC : 0 ≤ C)
    (hStolz : ‖(z : ℂ) - ζ‖ ≤ C * (1 - ‖(z : ℂ)‖)) :
    RiemannDynamics.hyperbolicDistDisk (z : ℂ) (discRadialPoint ζ hζ z : ℂ) ≤
      2 * Real.arsinh (C + 1) := by
  have hz := mem_ball_zero_iff.mp z.property
  have hrad : ‖ζ - (discRadialPoint ζ hζ z : ℂ)‖ = 1 - ‖(z : ℂ)‖ := by
    have he : ζ - (discRadialPoint ζ hζ z : ℂ) = ((1 - ‖(z : ℂ)‖ : ℝ) : ℂ) * ζ := by
      simp only [discRadialPoint, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - ‖(z : ℂ)‖)]
  apply disc_distance_le_of_equal_norm z (discRadialPoint ζ hζ z) (C + 1)
    (by linarith) (norm_discRadialPoint ζ hζ z)
  have htri := dist_triangle (z : ℂ) ζ (discRadialPoint ζ hζ z : ℂ)
  simp only [dist_eq_norm] at htri
  rw [hrad] at htri
  linarith

end MCWDClassification
