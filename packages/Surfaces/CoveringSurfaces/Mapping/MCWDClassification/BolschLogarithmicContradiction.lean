module
public import MCWDClassification.BolschReciprocalPowerIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace MCWDClassification

/-- The reciprocal-power derivative density in Bolsch's argument is genuinely
interval integrable, although its numerator is only an a.e. derivative. -/
theorem bolsch_intervalIntegrable_deriv_div_rpow {J : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hJ : AbsolutelyContinuousOnInterval J a b)
    (hmono : MonotoneOn J (Icc a b)) (hpos : 0 < J a) :
    IntervalIntegrable (fun t => deriv J t / (J t) ^ (3 / 2 : ℝ)) volume a b := by
  have hpow : ContinuousOn (fun t => (J t) ^ (3 / 2 : ℝ)) (uIcc a b) :=
    hJ.continuousOn.rpow_const (fun _ _ => Or.inr (by norm_num))
  have hne (t : ℝ) (ht : t ∈ uIcc a b) : (J t) ^ (3 / 2 : ℝ) ≠ 0 := by
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    exact (Real.rpow_pos_of_pos
      (lt_of_lt_of_le hpos (hmono ⟨le_rfl, hab⟩ ht' ht'.1)) _).ne'
  have hc : ContinuousOn (fun t => ((J t) ^ (3 / 2 : ℝ))⁻¹) (uIcc a b) :=
    hpow.inv₀ hne
  simpa only [div_eq_mul_inv] using hJ.intervalIntegrable_deriv.mul_continuousOn hc

/-- The logarithmic contradiction on printed p551 of Bolsch's Lemma3.
An absolutely continuous increasing positive primitive cannot satisfy the
source reciprocal-power differential lower bound on almost every late radius.
The fixed original integral anchor is left untouched; `a` is a later positive
cutoff, exactly as in the source. -/
theorem bolsch_no_ae_reciprocal_power_lower_bound {J : ℝ → ℝ} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hpos : 0 < J a)
    (hmono : MonotoneOn J (Ici a))
    (hAC : ∀ b ≥ a, AbsolutelyContinuousOnInterval J a b)
    (hlower : ∀ᵐ t : ℝ, a ≤ t → c / t ≤ deriv J t / (J t) ^ (3 / 2 : ℝ)) :
    False := by
  let C : ℝ := 2 * (J a) ^ (-1 / 2 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let b : ℝ := a * Real.exp (C / c + 1)
  have hexp : 1 < Real.exp (C / c + 1) := by
    apply Real.one_lt_exp_iff.mpr
    positivity
  have hab : a ≤ b := by dsimp [b]; nlinarith
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hJ : AbsolutelyContinuousOnInterval J a b := hAC b hab
  have hm : MonotoneOn J (Icc a b) := hmono.mono (fun _ hx => hx.1)
  have hi : IntervalIntegrable (fun t : ℝ => c / t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro x hx
    have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hx
    exact (lt_of_lt_of_le ha hx'.1).ne'
  have hj := bolsch_intervalIntegrable_deriv_div_rpow hab hJ hm hpos
  have hl : ∀ᵐ t ∂volume.restrict (Icc a b),
      c / t ≤ deriv J t / (J t) ^ (3 / 2 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hlower] with t ht hmem
    exact ht hmem.1
  have hle := intervalIntegral.integral_mono_ae_restrict hab hi hj hl
  have hu := bolsch_integral_deriv_div_rpow_le hab hJ hm hpos
  have heq : (∫ t in a..b, c / t) = C + c := by
    calc
      _ = c * ∫ t in a..b, 1 / t := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        ring
      _ = c * Real.log (b / a) := by rw [integral_one_div_of_pos ha hb]
      _ = c * (C / c + 1) := by
        dsimp [b]
        rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
      _ = C + c := by field_simp
  rw [heq] at hle
  change (∫ t in a..b, deriv J t / (J t) ^ (3 / 2 : ℝ)) ≤ C at hu
  linarith

end MCWDClassification
