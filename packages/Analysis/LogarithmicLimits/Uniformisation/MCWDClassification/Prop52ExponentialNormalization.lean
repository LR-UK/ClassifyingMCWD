module
public import MCWDClassification.TranslationExponential

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The negatively oriented exponential in the revised sketch of
Proposition 5.2 is the existing translation exponential at the reflected
coordinate. Its sign is kept explicit for subsequent logarithmic limits. -/
theorem prop52_negative_exponential_eq (t : ℝ) (z : ℂ) :
    translationExp t (-z) = Complex.exp (-Complex.I * z * ((2 * Real.pi / t : ℝ) : ℂ)) := by
  unfold translationExp
  congr 1
  ring

/-- With the author's negative orientation, logarithmic modulus is the
positive multiple of imaginary height appearing in the revised display. -/
theorem prop52_log_norm_negative_exponential (t : ℝ) (z : ℂ) :
    Real.log ‖translationExp t (-z)‖ = (2 * Real.pi / t) * z.im := by
  rw [norm_translationExp, Real.log_exp]
  simp only [Complex.neg_im]
  ring

/--Source: source/MCWD.pdf.                      
                                                                  -/
theorem prop52_scaled_log_norm_negative_exponential (t : ℝ) (ht : t ≠ 0) (z : ℂ) :
    t * Real.log ‖translationExp t (-z)‖ / (2 * Real.pi) = z.im := by
  rw [prop52_log_norm_negative_exponential]
  field_simp

end MCWDClassification