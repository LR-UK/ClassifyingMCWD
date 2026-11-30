module
public import MCWDClassification.DiscAutomorphismParameterTopology

@[expose] public section
open Set Function Metric Filter Topology
open scoped Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Derivative of the standard rational formula at the origin. -/
theorem discStandardFormula_hasDerivAt (u : Circle) (a : ℂ) :
    HasDerivAt (fun z : ℂ => (u : ℂ) * ((z - a) / (1 - conj a * z)))
      ((u : ℂ) * (1 - conj a * a)) 0 := by
  have hd := ((hasDerivAt_id (0 : ℂ)).sub_const a).div
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      ((hasDerivAt_id (0 : ℂ)).const_mul (conj a))) (by simp)
  convert hd.const_mul (u : ℂ) using 1
  · funext z
    rfl
  · simp only [Pi.sub_apply, id_eq, mul_zero, sub_zero, mul_one, zero_sub, one_pow, div_one]
    ring

/-- Coordinate derivative of the automorphism, using the paper's origin. -/
theorem discStandardAut_deriv_zero (u : Circle) (a : unitDisc) :
    deriv (planeExtension (fun z => ((discStandardAut u a).val z : ℂ))) 0 =
      (u : ℂ) * ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have he : planeExtension (fun z => ((discStandardAut u a).val z : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z : ℂ => (u : ℂ) * ((z - (a : ℂ)) / (1 - conj (a : ℂ) * z))) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with z hz
    change planeExtension _ (⟨z, hz⟩ : unitDisc) = _
    rw [planeExtension_coe, discStandardAut_formula]
  rw [he.deriv_eq, (discStandardFormula_hasDerivAt u a).deriv, Complex.conj_mul']
  push_cast
  rfl

theorem discAut_deriv_zero (e : DiscAut) :
    deriv (planeExtension (fun z => (e.val z : ℂ))) 0 =
      (discAutCircle e : ℂ) * ((1 - ‖(e.val.symm discZero : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have h := discStandardAut_deriv_zero (discAutCircle e) (e.val.symm discZero)
  rwa [discStandardAut_parameters] at h

theorem discAut_deriv_scale_pos (e : DiscAut) :
    0 < 1 - ‖(e.val.symm discZero : ℂ)‖ ^ 2 := by
  have hn : ‖(e.val.symm discZero : ℂ)‖ < 1 :=
    mem_ball_zero_iff.mp (e.val.symm discZero).property
  nlinarith [norm_nonneg (e.val.symm discZero : ℂ)]

/-- The circle parameter is exactly the unit direction of the derivative. -/
theorem discAut_normalized_deriv_zero (e : DiscAut) :
    deriv (planeExtension (fun z => (e.val z : ℂ))) 0 /
      (‖deriv (planeExtension (fun z => (e.val z : ℂ))) 0‖ : ℂ) =
        (discAutCircle e : ℂ) := by
  rw [discAut_deriv_zero]
  have hp := discAut_deriv_scale_pos e
  have hn : ‖((1 - ‖(e.val.symm discZero : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ =
      1 - ‖(e.val.symm discZero : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  rw [norm_mul, Circle.norm_coe, one_mul, hn]
  have hne : ((1 - ‖(e.val.symm discZero : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hp)
  exact mul_div_cancel_right₀ _ hne

end MCWDClassification

