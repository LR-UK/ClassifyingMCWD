module
public import MCWDClassification.CayleyTranslationCoordinates

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

/-- An affine bijection of the upper half-plane has positive real slope and
real intercept. This supplies the coefficient step in the boundary-coordinate
classification, without assuming that the conjugated group is affine. -/
theorem affine_halfPlane_coefficients (A B : ℂ)
    (hmap : MapsTo (fun w => A * w + B) translationHalfPlane translationHalfPlane)
    (honto : SurjOn (fun w => A * w + B) translationHalfPlane translationHalfPlane) :
    ∃ a b : ℝ, 0 < a ∧ A = (a : ℂ) ∧ B = (b : ℂ) := by
  have hpos (x y : ℝ) (hy : 0 < y) : 0 < A.re * y + A.im * x + B.im := by
    have h := hmap (show (⟨x, y⟩ : ℂ) ∈ translationHalfPlane from hy)
    simpa [translationHalfPlane, Complex.mul_im] using h
  have hAi : A.im = 0 := by
    by_contra hn
    have h := hpos (-(A.re + B.im + 1) / A.im) 1 zero_lt_one
    have he : A.im * (-(A.re + B.im + 1) / A.im) = -(A.re + B.im + 1) := by
      field_simp
    rw [he] at h
    linarith
  have hA : A ≠ 0 := by
    intro hz
    obtain ⟨v, hv, he⟩ := honto (show Complex.I ∈ translationHalfPlane by
      simp [translationHalfPlane])
    obtain ⟨w, hw, hf⟩ := honto (show (2 * Complex.I) ∈ translationHalfPlane by
      norm_num [translationHalfPlane])
    have he' := congrArg Complex.im he
    have hf' := congrArg Complex.im hf
    simp [hz] at he' hf'
    linarith
  have hAr : A.re ≠ 0 := by
    intro hz
    apply hA
    apply Complex.ext <;> simp [hz, hAi]
  have hArpos : 0 < A.re := by
    by_contra hn
    have hneg : A.re < 0 := lt_of_le_of_ne (le_of_not_gt hn) hAr
    have hy : 0 < (|B.im| + 1) / (-A.re) := div_pos (by positivity) (by linarith)
    have h := hpos 0 ((|B.im| + 1) / (-A.re)) hy
    have he : A.re * ((|B.im| + 1) / (-A.re)) = -(|B.im| + 1) := by
      field_simp
    rw [he] at h
    have hb := le_abs_self B.im
    linarith
  have hBi_nonneg : 0 ≤ B.im := by
    by_contra hn
    have hn' : B.im < 0 := lt_of_not_ge hn
    have hy : 0 < -B.im / (2 * A.re) := div_pos (by linarith) (by positivity)
    have h := hpos 0 (-B.im / (2 * A.re)) hy
    have he : A.re * (-B.im / (2 * A.re)) = -B.im / 2 := by
      field_simp
    rw [he] at h
    linarith
  have hBi : B.im = 0 := by
    by_contra hn
    have hp : 0 < B.im := lt_of_le_of_ne hBi_nonneg (Ne.symm hn)
    obtain ⟨w, hw, he⟩ := honto
      (show (⟨0, B.im / 2⟩ : ℂ) ∈ translationHalfPlane from half_pos hp)
    have hw' : 0 < w.im := hw
    have he' := congrArg Complex.im he
    simp only [Complex.add_im, Complex.mul_im, hAi, zero_mul, add_zero] at he'
    have hprod := mul_pos hArpos hw'
    change A.re * w.im + B.im = B.im / 2 at he'
    linarith
  refine ⟨A.re, B.re, hArpos, ?_, ?_⟩
  · apply Complex.ext <;> simp [hAi]
  · apply Complex.ext <;> simp [hBi]

end MCWDClassification
