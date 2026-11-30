module
public import MCWDClassification.TranslationModels

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Explicit imaginary part of the positive affine normalisation sending
the chosen base point to zero and the lower boundary to height -1. -/
theorem prop52_affine_normalization_im (a z : ℂ) (ha : 0 < a.im) :
    ((z - a) * (((a.im)⁻¹ : ℝ) : ℂ)).im = z.im / a.im - 1 := by
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.sub_im, mul_zero, zero_add, div_eq_mul_inv]
  rw [sub_mul, mul_inv_cancel₀ ha.ne']

/-- The normalised half-plane is exactly the one in the revised sketch. -/
theorem prop52_affine_normalization_halfPlane_image
    (a : ℂ) (ha : a ∈ translationHalfPlane) :
    (fun z : ℂ => (z - a) * (((a.im)⁻¹ : ℝ) : ℂ)) '' translationHalfPlane =
      {w : ℂ | -1 < w.im} := by
  have ha' : 0 < a.im := ha
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, prop52_affine_normalization_im a z ha']
    have hpos := div_pos (show 0 < z.im from hz) ha'
    linarith
  · intro hw
    let z : ℂ := w * (a.im : ℂ) + a
    have hz : z ∈ translationHalfPlane := by
      change 0 < (w * (a.im : ℂ) + a).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      nlinarith [show -1 < w.im from hw]
    refine ⟨z, hz, ?_⟩
    dsimp [z]
    rw [add_sub_cancel_right, mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ ha'.ne', Complex.ofReal_one, mul_one]

/-- A positive strip normalises to (-1,b), with the exact transformed
upper height used for the varying strip models. -/
theorem prop52_affine_normalization_strip_image
    (a : ℂ) (height : ℝ) (ha : a ∈ translationStrip height) :
    (fun z : ℂ => (z - a) * (((a.im)⁻¹ : ℝ) : ℂ)) '' translationStrip height =
      {w : ℂ | -1 < w.im ∧ w.im < height / a.im - 1} := by
  have ha' : 0 < a.im := ha.1
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, prop52_affine_normalization_im a z ha']
    refine ⟨?_, sub_lt_sub_right (div_lt_div_of_pos_right hz.2 ha') 1⟩
    have hpos := div_pos hz.1 ha'
    linarith
  · intro hw
    let z : ℂ := w * (a.im : ℂ) + a
    have hz : z ∈ translationStrip height := by
      change 0 < (w * (a.im : ℂ) + a).im ∧ (w * (a.im : ℂ) + a).im < height
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      have hhi : (w.im + 1) * a.im < height := (lt_div_iff₀ ha').mp (by linarith [hw.2])
      constructor <;> nlinarith [show -1 < w.im from hw.1]
    refine ⟨z, hz, ?_⟩
    dsimp [z]
    rw [add_sub_cancel_right, mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ ha'.ne', Complex.ofReal_one, mul_one]

end MCWDClassification