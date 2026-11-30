module
public import MCWDClassification.TranslationModels
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

/-- The principal logarithm maps the upper half-plane into the strip of height pi. -/
theorem log_halfPlane_mapsTo :
    MapsTo Complex.log translationHalfPlane (translationStrip Real.pi) := by
  intro z hz
  change 0 < (Complex.log z).im ∧ (Complex.log z).im < Real.pi
  rw [Complex.log_im]
  have hp : 0 < z.im := hz
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hp))⟩
  have hn := Complex.arg_nonneg_iff.mpr hp.le
  have hne : Complex.arg z ≠ 0 := by
    intro h
    exact (ne_of_gt hp) (Complex.arg_eq_zero_iff.mp h).2
  exact lt_of_le_of_ne hn (Ne.symm hne)

theorem exp_strip_mapsTo :
    MapsTo Complex.exp (translationStrip Real.pi) translationHalfPlane := by
  intro z hz
  change 0 < (Complex.exp z).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

theorem analyticOnNhd_log_halfPlane :
    AnalyticOnNhd ℂ Complex.log translationHalfPlane := by
  intro z hz
  apply analyticAt_clog
  exact Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz))

theorem analyticOnNhd_exp_strip :
    AnalyticOnNhd ℂ Complex.exp (translationStrip Real.pi) :=
  fun _ _ => analyticAt_cexp

theorem exp_log_halfPlane {z : ℂ} (hz : z ∈ translationHalfPlane) :
    Complex.exp (Complex.log z) = z := by
  apply Complex.exp_log
  intro h
  have hp : 0 < z.im := hz
  simp [h] at hp

theorem log_exp_strip {z : ℂ} (hz : z ∈ translationStrip Real.pi) :
    Complex.log (Complex.exp z) = z :=
  Complex.log_exp (lt_trans (neg_neg_of_pos Real.pi_pos) hz.1) hz.2.le

/-- Positive dilations become real translations in logarithmic coordinates. -/
theorem log_positive_dilation {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ translationHalfPlane) :
    Complex.log ((s : ℂ) * z) = Complex.log z + (Real.log s : ℂ) := by
  have hn : z ≠ 0 := by
    intro h
    have hp : 0 < z.im := hz
    simp [h] at hp
  rw [Complex.log_ofReal_mul hs hn, add_comm]

end MCWDClassification

