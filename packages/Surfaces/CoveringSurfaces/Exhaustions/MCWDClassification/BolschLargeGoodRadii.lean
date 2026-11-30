module
public import MCWDClassification.BolschLogarithmicContradiction

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace MCWDClassification

/-- The large-good-radius step of Bolsch's Lemma3, retaining its exponent3/4.
`J` is the positive increasing integral primitive, and the a.e. squared-length
estimate is the preceding Cauchy--Schwarz/area-derivative step. Good radii can
also be selected outside any prescribed null exceptional set (`P`). These
calculus inputs must be instantiated from the actual moving cut domains;
no dynamical or covering-surface conclusion is assumed here. -/
theorem bolsch_exists_large_good_radius {J L : ℝ → ℝ} {P : ℝ → Prop} {a : ℝ}
    (ha : 0 < a) (hpos : 0 < J a) (hmono : MonotoneOn J (Ici a))
    (hAC : ∀ b ≥ a, AbsolutelyContinuousOnInterval J a b)
    (hcs : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv J t)
    (hP : ∀ᵐ t : ℝ, P t) (R : ℝ) :
    ∃ r ≥ R, a ≤ r ∧ P r ∧ L r < (J r) ^ (3 / 4 : ℝ) := by
  by_contra hn
  push Not at hn
  let A : ℝ := max R a
  have hAa : a ≤ A := le_max_right _ _
  have hAR : R ≤ A := le_max_left _ _
  have hA : 0 < A := lt_of_lt_of_le ha hAa
  have hJA : 0 < J A := lt_of_lt_of_le hpos (hmono le_rfl hAa hAa)
  have hm : MonotoneOn J (Ici A) := hmono.mono (Ici_subset_Ici.mpr hAa)
  have hac : ∀ b ≥ A, AbsolutelyContinuousOnInterval J A b := by
    intro b hb
    apply (hAC b (hAa.trans hb)).mono
    rw [uIcc_of_le hb, uIcc_of_le (hAa.trans hb)]
    exact Icc_subset_Icc hAa le_rfl
  apply bolsch_no_ae_reciprocal_power_lower_bound hA
    (c := 1 / (2 * Real.pi)) (by positivity) hJA hm hac
  filter_upwards [hcs, hP] with t htcs htP ht
  have hta : a ≤ t := hAa.trans ht
  have htR : R ≤ t := hAR.trans ht
  have htpos : 0 < t := lt_of_lt_of_le ha hta
  have hJpos : 0 < J t := lt_of_lt_of_le hpos (hmono le_rfl hta hta)
  have hlarge : (J t) ^ (3 / 4 : ℝ) ≤ L t := hn t htR hta htP
  have hp : 0 ≤ (J t) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hJpos.le _
  have hsq : (J t) ^ (3 / 2 : ℝ) ≤ (L t) ^ 2 := by
    calc
      _ = ((J t) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJpos.le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ hp hlarge 2
  have hbound := hsq.trans (htcs hta)
  apply (div_le_div_iff₀ htpos (Real.rpow_pos_of_pos hJpos _)).mpr
  calc
    _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi * t) * deriv J t) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by field_simp

end MCWDClassification
