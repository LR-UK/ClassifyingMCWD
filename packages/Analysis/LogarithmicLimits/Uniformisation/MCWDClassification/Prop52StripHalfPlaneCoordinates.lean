module
public import MCWDClassification.Prop52HalfPlanePeriodMetric
public import MCWDClassification.LogStripCoordinates

/-! Explicit strip/half-plane coordinates for the classical annulus period
comparison. These reuse the existing principal-logarithm strip endpoints. -/
@[expose] public section
open Set Metric Complex
noncomputable section
namespace MCWDClassification

/-- The exponential coordinate from a horizontal strip of height H to
the upper half-plane. -/
def stripHalfPlaneExp (H : ℝ) (z : ℂ) : ℂ := Complex.exp ((Real.pi/H : ℝ)*z)

/-- Its actual principal-logarithm inverse. -/
def halfPlaneStripLog (H : ℝ) (w : ℂ) : ℂ := (H/Real.pi : ℝ)*Complex.log w

 theorem stripHalfPlaneExp_mapsTo {H : ℝ} (hH : 0 < H) :
    MapsTo (stripHalfPlaneExp H) (translationStrip H) translationHalfPlane := by
  intro z hz
  apply exp_strip_mapsTo
  change 0 < ((Real.pi/H : ℝ) * z).im ∧ ((Real.pi/H : ℝ) * z).im < Real.pi
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hc : 0 < Real.pi/H := div_pos Real.pi_pos hH
  exact ⟨mul_pos hc hz.1, by
    have hh := mul_lt_mul_of_pos_left hz.2 hc
    simpa only [div_mul_cancel₀ _ hH.ne'] using hh⟩

 theorem halfPlaneStripLog_mapsTo {H : ℝ} (hH : 0 < H) :
    MapsTo (halfPlaneStripLog H) translationHalfPlane (translationStrip H) := by
  intro w hw
  have hl := log_halfPlane_mapsTo hw
  change 0 < ((H/Real.pi : ℝ) * Complex.log w).im ∧
    ((H/Real.pi : ℝ) * Complex.log w).im < H
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hc : 0 < H/Real.pi := div_pos hH Real.pi_pos
  exact ⟨mul_pos hc hl.1, by
    have hh := mul_lt_mul_of_pos_left hl.2 hc
    simpa only [div_mul_cancel₀ _ Real.pi_ne_zero] using hh⟩

 theorem stripHalfPlaneExp_halfPlaneStripLog {H : ℝ} (hH : 0 < H)
    {w : ℂ} (hw : w ∈ translationHalfPlane) :
    stripHalfPlaneExp H (halfPlaneStripLog H w) = w := by
  have hc : (Real.pi/H : ℝ)*(H/Real.pi) = 1 := by field_simp
  dsimp only [stripHalfPlaneExp, halfPlaneStripLog]
  rw [← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_one, one_mul]
  exact exp_log_halfPlane hw

 theorem halfPlaneStripLog_stripHalfPlaneExp {H : ℝ} (hH : 0 < H)
    {z : ℂ} (hz : z ∈ translationStrip H) :
    halfPlaneStripLog H (stripHalfPlaneExp H z) = z := by
  have hc : (H/Real.pi : ℝ)*(Real.pi/H) = 1 := by field_simp
  have hp : (Real.pi/H : ℝ)*z ∈ translationStrip Real.pi := by
    change 0 < ((Real.pi/H : ℝ)*z).im ∧ ((Real.pi/H : ℝ)*z).im < Real.pi
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hc' : 0 < Real.pi/H := div_pos Real.pi_pos hH
    refine ⟨mul_pos hc' hz.1, ?_⟩
    simpa only [div_mul_cancel₀ _ hH.ne'] using mul_lt_mul_of_pos_left hz.2 hc'
  dsimp only [halfPlaneStripLog, stripHalfPlaneExp]
  rw [log_exp_strip hp, ← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_one, one_mul]

 theorem differentiable_stripHalfPlaneExp (H : ℝ) : Differentiable ℂ (stripHalfPlaneExp H) :=
  ((differentiable_const ((Real.pi/H : ℝ) : ℂ)).mul differentiable_id).cexp

 theorem differentiableOn_halfPlaneStripLog (H : ℝ) :
    DifferentiableOn ℂ (halfPlaneStripLog H) translationHalfPlane :=
  (differentiableOn_const ((H/Real.pi : ℝ) : ℂ)).mul analyticOnNhd_log_halfPlane.differentiableOn

 theorem stripHalfPlaneExp_add_real (H t : ℝ) (z : ℂ) :
    stripHalfPlaneExp H (z + (t : ℂ)) =
      (Real.exp (Real.pi*t/H) : ℂ) * stripHalfPlaneExp H z := by
  dsimp only [stripHalfPlaneExp]
  rw [mul_add, Complex.exp_add]
  have he : (((Real.pi/H : ℝ) : ℂ)*(t : ℂ)) = ((Real.pi*t/H : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_exp]
  exact mul_comm _ _

 theorem stripHalfPlaneExp_re_zero_at_midline {H : ℝ} (hH : 0 < H) {z : ℂ}
    (hz : z.im = H/2) : (stripHalfPlaneExp H z).re = 0 := by
  have hi : (((Real.pi/H : ℝ) : ℂ)*z).im = Real.pi/2 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hz]
    field_simp
  simp only [stripHalfPlaneExp, Complex.exp_re, hi, Real.cos_pi_div_two, mul_zero]

end MCWDClassification

