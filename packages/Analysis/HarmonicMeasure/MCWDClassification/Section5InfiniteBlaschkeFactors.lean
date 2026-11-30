module
public import FunctionTheory.Conformal.FiniteBlaschke
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
open Set Metric Filter Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The standard normalised Blaschke factor. At a nonzero zero a its
value at the origin is |a|; the zero-at-origin factor is z itself. -/
def normalizedBlaschkeFactor (a z : ℂ) : ℂ :=
  if a = 0 then z else -(conj a / (‖a‖ : ℂ)) * FunctionTheory.blaschkeFactor a z

/-- The normalising phase has norm one. -/
theorem norm_blaschke_normalizing_phase {a : ℂ} (ha : a ≠ 0) :
    ‖-(conj a / (‖a‖ : ℂ))‖ = 1 := by
  simp only [norm_neg, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr ha)

theorem norm_normalizedBlaschkeFactor_lt_one {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖normalizedBlaschkeFactor a z‖ < 1 := by
  by_cases ha0 : a = 0
  · simpa only [normalizedBlaschkeFactor, ite_eq_left ha0] using hz
  · rw [normalizedBlaschkeFactor, ite_eq_right ha0, norm_mul,
      norm_blaschke_normalizing_phase ha0, one_mul]
    exact FunctionTheory.norm_blaschkeFactor_lt_one ha hz

theorem analyticAt_normalizedBlaschkeFactor {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : AnalyticAt ℂ (normalizedBlaschkeFactor a) z := by
  by_cases ha0 : a = 0
  · have heq : normalizedBlaschkeFactor a = id := by
      funext w
      simp [normalizedBlaschkeFactor, ha0]
    rw [heq]
    exact analyticAt_id
  · have heq : normalizedBlaschkeFactor a =
        (fun w => -(conj a / (‖a‖ : ℂ)) * FunctionTheory.blaschkeFactor a w) := by
      funext w
      exact ite_eq_right ha0
    rw [heq]
    apply AnalyticAt.mul analyticAt_const
    unfold FunctionTheory.blaschkeFactor
    exact (analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (FunctionTheory.blaschke_denominator_ne_zero ha hz.le)

theorem normalizedBlaschkeFactor_ne_zero {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hza : z ≠ a) : normalizedBlaschkeFactor a z ≠ 0 := by
  by_cases ha0 : a = 0
  · simpa [normalizedBlaschkeFactor, ha0] using hza
  · rw [normalizedBlaschkeFactor, ite_eq_right ha0]
    apply mul_ne_zero
    · apply norm_ne_zero_iff.mp
      rw [norm_blaschke_normalizing_phase ha0]
      norm_num
    · exact div_ne_zero (sub_ne_zero.mpr hza)
        (FunctionTheory.blaschke_denominator_ne_zero ha hz.le)

/-- The standard factorisation of the error from one. It yields the
compact-uniform summable bound in the infinite Blaschke construction. -/
theorem one_sub_normalizedBlaschkeFactor {a z : ℂ} (ha : a ≠ 0)
    (hden : 1 - conj a * z ≠ 0) :
    1 - normalizedBlaschkeFactor a z =
      ((1 - ‖a‖ : ℝ) : ℂ) * (1 + (conj a / (‖a‖ : ℂ)) * z) / (1 - conj a * z) := by
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
  have hsq : conj a * a = (‖a‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj']
  simp only [normalizedBlaschkeFactor, ite_eq_right ha, FunctionTheory.blaschkeFactor,
    Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [hn, hden]
  linear_combination -hsq

/-- The normalised factors approach one at a summable rate on every
compact subdisc. The bound includes the zero-at-origin factor. -/
theorem norm_normalizedBlaschkeFactor_sub_one_le {a z : ℂ} {R : ℝ}
    (ha : ‖a‖ < 1) (hR : 0 ≤ R) (hR1 : R < 1) (hz : ‖z‖ ≤ R) :
    ‖normalizedBlaschkeFactor a z - 1‖ ≤ ((1 + R) / (1 - R)) * (1 - ‖a‖) := by
  have hdpos : 0 < 1 - R := sub_pos.mpr hR1
  by_cases ha0 : a = 0
  · have hnorm : ‖z - 1‖ ≤ 1 + R := by
      have ht := norm_sub_le z (1 : ℂ)
      simp only [norm_one] at ht
      linarith
    have hfrac : 1 + R ≤ (1 + R) / (1 - R) :=
      (le_div_iff₀ hdpos).mpr (by nlinarith)
    simpa [normalizedBlaschkeFactor, ha0]
      using hnorm.trans hfrac
  · have hden := FunctionTheory.blaschke_denominator_ne_zero ha (hz.trans hR1.le)
    have hphase : ‖conj a / (‖a‖ : ℂ)‖ = 1 := by
      simpa only [norm_neg] using norm_blaschke_normalizing_phase ha0
    have hnum : ‖1 + (conj a / (‖a‖ : ℂ)) * z‖ ≤ 1 + R := by
      have ht := norm_add_le (1 : ℂ) ((conj a / (‖a‖ : ℂ)) * z)
      simp only [norm_one, norm_mul, hphase, one_mul] at ht
      exact ht.trans (add_le_add_right hz 1)
    have hdenlb : 1 - R ≤ ‖1 - conj a * z‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (conj a * z)
      simp only [norm_one, norm_mul, Complex.norm_conj] at ht
      have hm := mul_le_mul_of_nonneg_right ha.le (norm_nonneg z)
      nlinarith
    have hnonneg : 0 ≤ (1 - ‖a‖) * (1 + R) := mul_nonneg (sub_nonneg.mpr ha.le) (by positivity)
    calc
      ‖normalizedBlaschkeFactor a z - 1‖ =
          (1 - ‖a‖) * ‖1 + (conj a / (‖a‖ : ℂ)) * z‖ / ‖1 - conj a * z‖ := by
        rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 hden, norm_div, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha.le)]
      _ ≤ ((1 - ‖a‖) * (1 + R)) / ‖1 - conj a * z‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (sub_nonneg.mpr ha.le))
          (norm_nonneg _)
      _ ≤ ((1 - ‖a‖) * (1 + R)) / (1 - R) :=
        div_le_div_of_nonneg_left hnonneg hdpos hdenlb
      _ = ((1 + R) / (1 - R)) * (1 - ‖a‖) := by ring

end MCWDClassification