module
public import MCWDClassification.TranslationExponential

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- A logarithm supplies an exponential preimage for every nonzero point. -/
theorem exists_translationExp_preimage (t : ℝ) (ht : t ≠ 0) (w : ℂ) (hw : w ≠ 0) :
    ∃ z : ℂ, translationExp t z = w := by
  let c : ℂ := ((2 * Real.pi / t : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht))
    Complex.I_ne_zero
  refine ⟨Complex.log w / c, ?_⟩
  change Complex.exp (c * (Complex.log w / c)) = w
  rw [mul_div_cancel₀ _ hc, Complex.exp_log hw]

/-- The upper half-plane quotient has exactly the punctured unit-disc image. -/
theorem translationExp_image_halfPlane (t : ℝ) (ht : 0 < t) :
    translationExp t '' translationHalfPlane = {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < 1} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact translationExp_mem_puncturedDisc t ht z hz
  · intro hw
    obtain ⟨z, hz⟩ := exists_translationExp_preimage t (ne_of_gt ht) w (norm_pos_iff.mp hw.1)
    refine ⟨z, ?_, hz⟩
    have hc : 0 < 2 * Real.pi / t := div_pos (mul_pos (by norm_num) Real.pi_pos) ht
    have hh := hw.2
    rw [← hz, norm_translationExp, Real.exp_lt_one_iff] at hh
    change 0 < z.im
    nlinarith

/-- A finite horizontal strip maps exactly onto the corresponding round annulus. -/
theorem translationExp_image_strip (t : ℝ) (ht : 0 < t) (height : ℝ) :
    translationExp t '' translationStrip height =
      {w : ℂ | Real.exp (-(2 * Real.pi / t) * height) < ‖w‖ ∧ ‖w‖ < 1} := by
  have hc : 0 < 2 * Real.pi / t := div_pos (mul_pos (by norm_num) Real.pi_pos) ht
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change 0 < z.im ∧ z.im < height at hz
    simp only [Set.mem_ofPred_eq]
    rw [norm_translationExp]
    constructor
    · apply Real.exp_lt_exp.mpr
      nlinarith [hz.2]
    · apply Real.exp_lt_one_iff.mpr
      nlinarith [hz.1]
  · intro hw
    have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans hw.1
    obtain ⟨z, hz⟩ := exists_translationExp_preimage t (ne_of_gt ht) w (norm_pos_iff.mp hw0)
    refine ⟨z, ?_, hz⟩
    have hlow := hw.1
    have hupp := hw.2
    rw [← hz, norm_translationExp, Real.exp_lt_exp] at hlow
    rw [← hz, norm_translationExp, Real.exp_lt_one_iff] at hupp
    change 0 < z.im ∧ z.im < height
    constructor <;> nlinarith

end MCWDClassification
