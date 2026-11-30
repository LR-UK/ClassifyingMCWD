module
public import MCWDClassification.NormedCommutatorEstimate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace MCWDClassification

/-- Inverse bound near identity; no completeness assumption is needed. -/
theorem norm_units_inv_le_two {R : Type*} [NormedRing R] [NormOneClass R]
    (a : Rˣ) (ha : ‖(a : R) - 1‖ ≤ 1 / 2) : ‖(↑a⁻¹ : R)‖ ≤ 2 := by
  have hid : (↑a⁻¹ : R) = 1 + (1 - (a : R)) * ↑a⁻¹ := by
    simp [sub_mul]
  have hbound : ‖(↑a⁻¹ : R)‖ ≤ 1 + ‖(a : R) - 1‖ * ‖(↑a⁻¹ : R)‖ := by
    calc
      _ = ‖1 + (1 - (a : R)) * ↑a⁻¹‖ := congrArg norm hid
      _ ≤ ‖(1 : R)‖ + ‖(1 - (a : R)) * ↑a⁻¹‖ := norm_add_le _ _
      _ ≤ 1 + ‖(a : R) - 1‖ * ‖(↑a⁻¹ : R)‖ := by
        simpa only [norm_one, norm_sub_rev, add_comm] using
          add_le_add_left (norm_mul_le (1 - (a : R)) (↑a⁻¹ : R)) 1
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (↑a⁻¹ : R))]

/-- Two small units have a commutator at most half as far from identity
as either input. This is only the quantitative local step. -/
theorem norm_units_commutator_contracts {R : Type*} [NormedRing R] [NormOneClass R]
    (a b : Rˣ) (ha : ‖(a : R) - 1‖ ≤ 1 / 16) (hb : ‖(b : R) - 1‖ ≤ 1 / 16) :
    ‖(a : R) * b * ↑a⁻¹ * ↑b⁻¹ - 1‖ ≤
      (1 / 2) * min ‖(a : R) - 1‖ ‖(b : R) - 1‖ := by
  have hai := norm_units_inv_le_two a (ha.trans (by norm_num))
  have hbi := norm_units_inv_le_two b (hb.trans (by norm_num))
  have hprod := mul_le_mul hai hbi (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hc := norm_units_commutator_sub_one_le a b
  have h8 : ‖(a : R) * b * ↑a⁻¹ * ↑b⁻¹ - 1‖ ≤
      8 * ‖(a : R) - 1‖ * ‖(b : R) - 1‖ := by
    calc
      _ ≤ _ := hc
      _ = (2 * ‖(a : R) - 1‖ * ‖(b : R) - 1‖) *
          (‖(↑a⁻¹ : R)‖ * ‖(↑b⁻¹ : R)‖) := by ring
      _ ≤ (2 * ‖(a : R) - 1‖ * ‖(b : R) - 1‖) * (2 * 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg ((a : R) - 1))]
  · nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg ((b : R) - 1))]

end MCWDClassification
