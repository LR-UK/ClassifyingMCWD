module
public import MCWDClassification.TranslationModels
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Exponential coordinate for the quotient by real translations of period t. -/
def translationExp (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi / t : ℝ) : ℂ) * Complex.I * z)

/-- The exponential coordinate never reaches the puncture. -/
theorem translationExp_ne_zero (t : ℝ) (z : ℂ) : translationExp t z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Height in the translation domain determines the modulus in the annulus. -/
theorem norm_translationExp (t : ℝ) (z : ℂ) :
    ‖translationExp t z‖ = Real.exp (-(2 * Real.pi / t) * z.im) := by
  rw [translationExp, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- The fibres are exactly integer multiples of the real translation period. -/
theorem translationExp_eq_iff (t : ℝ) (ht : t ≠ 0) (z w : ℂ) :
    translationExp t z = translationExp t w ↔
      ∃ n : ℤ, z = w + ((n • t : ℝ) : ℂ) := by
  let c : ℂ := ((2 * Real.pi / t : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht))
    Complex.I_ne_zero
  have hct : c * (t : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
    dsimp [c]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht]
  change Complex.exp (c * z) = Complex.exp (c * w) ↔ _
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ hc ?_⟩
    rw [hn]
    simp only [zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
    calc
      c * w + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          c * w + (n : ℂ) * (c * (t : ℂ)) := by rw [hct]
      _ = c * (w + (n : ℂ) * (t : ℂ)) := by ring
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
    calc
      c * (w + (n : ℂ) * (t : ℂ)) = c * w + (n : ℂ) * (c * (t : ℂ)) := by ring
      _ = c * w + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [hct]

/-- The upper half-plane maps into the punctured unit disc for positive period. -/
theorem translationExp_mem_puncturedDisc (t : ℝ) (ht : 0 < t)
    (z : ℂ) (hz : z ∈ translationHalfPlane) :
    0 < ‖translationExp t z‖ ∧ ‖translationExp t z‖ < 1 := by
  refine ⟨norm_pos_iff.mpr (translationExp_ne_zero t z), ?_⟩
  rw [norm_translationExp, Real.exp_lt_one_iff]
  have hc : 0 < 2 * Real.pi / t := div_pos (mul_pos (by norm_num) Real.pi_pos) ht
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz

end MCWDClassification
