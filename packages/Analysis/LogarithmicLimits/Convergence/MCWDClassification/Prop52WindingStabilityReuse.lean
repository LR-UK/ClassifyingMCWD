module
public import RiemannDynamics.Analysis.Winding.Basic
public import MCWDClassification.Prop52UniformUnitCircleCollar

/-! Reuse of Riemann Dynamics continuous-curve winding endpoints for the
index-stability step of the classical expanding-annulus argument. -/
@[expose] public section
open Set Complex unitInterval
noncomputable section
namespace MCWDClassification
open RiemannDynamics

/-- The existing winding-number specification identifies an actual
logarithmic lift's integral endpoint increment. -/
theorem windingNumber_eq_integer_of_log_lift_increment
    (γ L : C(I, ℂ)) (hcl : γ 0 = γ 1) (hne : ∀ t, γ t ≠ 0)
    (hL : IsLogLiftOf L (shiftedCurve γ 0)) (j : ℤ)
    (hinc : L 1 - L 0 = 2*Real.pi*Complex.I*(j : ℂ)) :
    windingNumber γ 0 = j := by
  have hs := windingNumber_spec hcl hne hL
  have hc : (2*Real.pi*Complex.I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : ((windingNumber γ 0 : ℤ) : ℂ) = (j : ℂ) :=
    mul_left_cancel₀ hc (hs.symm.trans hinc)
  exact_mod_cast he

/-- The standard integral exponential loop has the stated winding number,
proved by the already verified logarithmic-lift specification. -/
theorem windingNumber_integer_exponential_loop
    (γ : C(I, ℂ)) (j : ℤ)
    (hγ : ∀ t, γ t = Complex.exp (2*Real.pi*Complex.I*(j : ℂ)*(t : ℝ))) :
    windingNumber γ 0 = j := by
  let L : C(I, ℂ) := ⟨fun t => 2*Real.pi*Complex.I*(j : ℂ)*(t : ℝ), by fun_prop⟩
  have he : Complex.exp (2*Real.pi*Complex.I*(j : ℂ)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨j, by ring⟩
  have hcl : γ 0 = γ 1 := by simp [hγ, he]
  have hne : ∀ t, γ t ≠ 0 := fun t => by rw [hγ]; exact Complex.exp_ne_zero _
  apply windingNumber_eq_integer_of_log_lift_increment γ L hcl hne ?_ j ?_
  · intro t
    simp only [shiftedCurve, ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_zero, hγ]
    rfl
  · simp [L]

/-- A uniform perturbation of the standard integral exponential loop by
less than one has its SAME winding number. This directly reuses RD's
`windingNumber_eq_of_dist_lt`; no new index-stability theory is developed. -/
theorem windingNumber_eq_integer_of_near_exponential_loop
    (γ : C(I, ℂ)) (hcl : γ 0 = γ 1) (j : ℤ)
    (hnear : ∀ t, ‖γ t - Complex.exp (2*Real.pi*Complex.I*(j : ℂ)*(t : ℝ))‖ < 1) :
    windingNumber γ 0 = j := by
  let η : C(I, ℂ) := ⟨fun t => Complex.exp (2*Real.pi*Complex.I*(j : ℂ)*(t : ℝ)), by fun_prop⟩
  have he : Complex.exp (2*Real.pi*Complex.I*(j : ℂ)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨j, by ring⟩
  have hηcl : η 0 = η 1 := by simp [η, he]
  have hηnorm (t : I) : ‖η t - 0‖ = 1 := by
    simp [η, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hs := windingNumber_eq_of_dist_lt hηcl hcl (fun t => by
    rw [hηnorm]
    exact hnear t)
  exact hs.symm.trans (windingNumber_integer_exponential_loop η j (fun _ => rfl))

end MCWDClassification

