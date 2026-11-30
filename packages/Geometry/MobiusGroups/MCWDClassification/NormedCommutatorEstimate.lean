module
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MCWDClassification

/-- Algebraic identity underlying the matrix small-commutator estimate. -/
theorem units_commutator_sub_one {R : Type*} [Ring R] (a b : Rˣ) :
    (a : R) * b * ↑a⁻¹ * ↑b⁻¹ - 1 =
      ((a - 1) * (b - 1) - (b - 1) * (a - 1)) * ↑a⁻¹ * ↑b⁻¹ := by
  have h : (a : R) * b - b * a =
      (a - 1) * (b - 1) - (b - 1) * (a - 1) := by noncomm_ring
  rw [← h, sub_mul, sub_mul]
  simp only [mul_assoc, Units.mul_inv, mul_one]

/-- Quantitative estimate used in the matrix proof of the Zassenhaus theorem.
No discreteness or nilpotency conclusion is assumed here. -/
theorem norm_units_commutator_sub_one_le {R : Type*} [NormedRing R] (a b : Rˣ) :
    ‖(a : R) * b * ↑a⁻¹ * ↑b⁻¹ - 1‖ ≤
      (2 * ‖(a : R) - 1‖ * ‖(b : R) - 1‖) * ‖(↑a⁻¹ : R)‖ * ‖(↑b⁻¹ : R)‖ := by
  rw [units_commutator_sub_one]
  have h : ‖((a : R) - 1) * (b - 1) - (b - 1) * (a - 1)‖ ≤
      2 * ‖(a : R) - 1‖ * ‖(b : R) - 1‖ := by
    calc
      _ ≤ ‖((a : R) - 1) * (b - 1)‖ + ‖((b : R) - 1) * (a - 1)‖ := norm_sub_le _ _
      _ ≤ ‖(a : R) - 1‖ * ‖(b : R) - 1‖ + ‖(b : R) - 1‖ * ‖(a : R) - 1‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by ring
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (norm_nonneg _))

end MCWDClassification
