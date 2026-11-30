module
public import MCWDClassification.Prop52ExponentialNormalization
public import MCWDClassification.TranslationExponentialImage
public import MCWDClassification.TranslationExponentialTopology

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The preimage of an actual round annulus under the author's negative
exponential is exactly a horizontal strip. The height bounds retain the
positive period and actual round radii, with no normalization change. -/
theorem prop52_negative_exponential_round_preimage
    (t r R : ℝ) (ht : 0 < t) (hr : 0 < r) (hR : 0 < R) :
    (fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} =
      {ζ : ℂ | (t / (2 * Real.pi)) * Real.log r < ζ.im ∧
        ζ.im < (t / (2 * Real.pi)) * Real.log R} := by
  have hk : 0 < 2 * Real.pi / t := div_pos Real.two_pi_pos ht
  have hi : (2 * Real.pi / t) * (t / (2 * Real.pi)) = 1 := by
    field_simp
  ext ζ
  change (r < ‖translationExp t (-ζ)‖ ∧ ‖translationExp t (-ζ)‖ < R) ↔ _
  have he : 0 < ‖translationExp t (-ζ)‖ := norm_pos_iff.mpr (translationExp_ne_zero _ _)
  rw [← Real.log_lt_log_iff hr he, ← Real.log_lt_log_iff he hR,
    prop52_log_norm_negative_exponential]
  have hlo : (t / (2 * Real.pi)) * Real.log r < ζ.im ↔
      Real.log r < (2 * Real.pi / t) * ζ.im := by
    rw [← mul_lt_mul_iff_of_pos_left hk, ← mul_assoc, hi, one_mul]
  have hhi : ζ.im < (t / (2 * Real.pi)) * Real.log R ↔
      (2 * Real.pi / t) * ζ.im < Real.log R := by
    rw [← mul_lt_mul_iff_of_pos_left hk, ← mul_assoc, hi, one_mul]
  exact and_congr hlo.symm hhi.symm
/-- The negative exponential still has exactly the expected round-annulus
image. A logarithmic preimage exists by the established exponential API. -/
theorem prop52_negative_exponential_round_image
    (t r R : ℝ) (ht : 0 < t) (hr : 0 < r) (hR : 0 < R) :
    (fun ζ : ℂ => translationExp t (-ζ)) ''
      {ζ : ℂ | (t / (2 * Real.pi)) * Real.log r < ζ.im ∧
        ζ.im < (t / (2 * Real.pi)) * Real.log R} =
      {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} := by
  rw [← prop52_negative_exponential_round_preimage t r R ht hr hR]
  apply image_preimage_eq_of_subset
  intro w hw
  obtain ⟨ζ, hζ⟩ := exists_translationExp_preimage t ht.ne' w
    (norm_pos_iff.mp (hr.trans hw.1))
  exact ⟨-ζ, by simpa only [neg_neg] using hζ⟩

/-- Integer-period changes of lifts preserve the author's negative
exponential. This is the precise invariance used to bound their real parts. -/
theorem prop52_negative_exponential_periodic
    (t : ℝ) (ht : t ≠ 0) (ζ : ℂ) (k : ℤ) :
    translationExp t (-(ζ + ((k • t : ℝ) : ℂ))) = translationExp t (-ζ) := by
  apply (translationExp_eq_iff t ht _ _).mpr
  refine ⟨-k, ?_⟩
  simp only [neg_zsmul, Complex.ofReal_neg]
  ring

end MCWDClassification



