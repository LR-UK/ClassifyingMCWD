module
public import MCWDClassification.Prop52StripPeriodComparison

/-! Nonzero integral deck period gives the classical height inequality
for an essential annular inclusion. The next transport must construct this
period from the actual inclusion; it is not assumed for the paper result. -/
@[expose] public section
open Set Complex
noncomputable section
namespace MCWDClassification

/-- A strip map with a nonzero integral period cannot map a wider strip
into a narrower one. This is the analytic core of annular monotonicity. -/
theorem strip_height_le_of_nonzero_integer_period
    {F : ℂ → ℂ} {H K : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hf : DifferentiableOn ℂ F (translationStrip H))
    (hm : MapsTo F (translationStrip H) (translationStrip K))
    (j : ℤ) (hj : j ≠ 0)
    (hper : ∀ z ∈ translationStrip H, F (z + 1) = F z + (j : ℂ)) : H ≤ K := by
  have hbound := strip_translation_period_height_bound hH hK hf hm 1 (j : ℝ)
    (by simpa only [Complex.ofReal_one, Complex.ofReal_intCast] using hper)
  have hjI : (1 : ℤ) ≤ |j| := by
    rcases lt_or_gt_of_ne hj with hjn | hjp
    · rw [abs_of_neg hjn]; omega
    · rw [abs_of_pos hjp]; omega
  have hjR : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hjI
  simp only [abs_one] at hbound
  have hh : |(j : ℝ)| * H ≤ K := by
    simpa only [one_mul] using (div_le_div_iff₀ hK hH).mp hbound
  nlinarith

end MCWDClassification

