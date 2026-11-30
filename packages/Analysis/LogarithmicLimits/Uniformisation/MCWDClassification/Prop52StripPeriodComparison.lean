module
public import MCWDClassification.Prop52StripHalfPlaneCoordinates

/-! The Schwarz--Pick period/height comparison. This is the analytic
input to essential annular inclusion monotonicity; no modulus inequality
is assumed. -/
@[expose] public section
open Set Metric Complex
noncomputable section
namespace MCWDClassification

/-- A holomorphic map between horizontal strips cannot increase the
translation period divided by strip height. The proof uses the actual
half-plane exponential conjugacy and Schwarz--Pick. -/
theorem strip_translation_period_height_bound
    {F : ℂ → ℂ} {H K : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hf : DifferentiableOn ℂ F (translationStrip H))
    (hm : MapsTo F (translationStrip H) (translationStrip K))
    (t s : ℝ) (hper : ∀ z ∈ translationStrip H, F (z + (t : ℂ)) = F z + (s : ℂ)) :
    |s|/K ≤ |t|/H := by
  let z₀ : ℂ := ⟨0,H/2⟩
  let z₁ : ℂ := z₀ + (t : ℂ)
  have hz₀ : z₀ ∈ translationStrip H := by
    change 0 < H/2 ∧ H/2 < H
    constructor <;> linarith
  have hz₁ : z₁ ∈ translationStrip H := by
    change 0 < (z₀+(t : ℂ)).im ∧ (z₀+(t : ℂ)).im < H
    have hh : 0 < z₀.im ∧ z₀.im < H := hz₀
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hh
  let u : UpperHalfPlane := ⟨stripHalfPlaneExp H z₀, stripHalfPlaneExp_mapsTo hH hz₀⟩
  let v : UpperHalfPlane := ⟨stripHalfPlaneExp H z₁, stripHalfPlaneExp_mapsTo hH hz₁⟩
  let G : ℂ → ℂ := fun w => stripHalfPlaneExp K (F (halfPlaneStripLog H w))
  have hlog := halfPlaneStripLog_mapsTo hH
  have hGd : DifferentiableOn ℂ G translationHalfPlane :=
    (differentiable_stripHalfPlaneExp K).differentiableOn.comp
      (hf.comp (differentiableOn_halfPlaneStripLog H) hlog) (hm.comp hlog)
  have hGm : MapsTo G translationHalfPlane translationHalfPlane :=
    (stripHalfPlaneExp_mapsTo hK).comp (hm.comp hlog)
  let U : UpperHalfPlane := ⟨G u, hGm u.im_pos⟩
  let V : UpperHalfPlane := ⟨G v, hGm v.im_pos⟩
  have hscale : (v : ℂ) = (Real.exp (Real.pi*t/H) : ℂ)*(u : ℂ) :=
    stripHalfPlaneExp_add_real H t z₀
  have htarget : (V : ℂ) = (Real.exp (Real.pi*s/K) : ℂ)*(U : ℂ) := by
    change stripHalfPlaneExp K (F (halfPlaneStripLog H (stripHalfPlaneExp H z₁))) =
      (Real.exp (Real.pi*s/K) : ℂ)*
        stripHalfPlaneExp K (F (halfPlaneStripLog H (stripHalfPlaneExp H z₀)))
    rw [halfPlaneStripLog_stripHalfPlaneExp hH hz₁,
      halfPlaneStripLog_stripHalfPlaneExp hH hz₀, hper z₀ hz₀,
      stripHalfPlaneExp_add_real]
  have huaxis : u.re = 0 := stripHalfPlaneExp_re_zero_at_midline hH rfl
  have hbound : |Real.pi*s/K| ≤ |Real.pi*t/H| :=
    (abs_log_dilation_le_halfPlane_dist U V _ htarget).trans
      ((schwarzPick_halfPlane hGd hGm u v).trans_eq
        (halfPlane_dist_dilation_eq_on_axis u v _ huaxis hscale))
  have hb : Real.pi*(|s|/K) ≤ Real.pi*(|t|/H) := by
    simpa only [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hH,
      abs_of_pos hK, mul_div_assoc] using hbound
  nlinarith [Real.pi_pos]

end MCWDClassification

