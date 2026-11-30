module
public import MCWDClassification.DiscAutomorphismFixedEquation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- The two complex roots of a genuine quadratic, with their product. -/
theorem complex_quadratic_roots_product (A B C : ℂ) (hA : A ≠ 0) :
    ∃ x y : ℂ, A * x ^ 2 + B * x + C = 0 ∧
      A * y ^ 2 + B * y + C = 0 ∧ x * y = C / A := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim A B C)
  let x := (-B + s) / (2 * A)
  let y := (-B - s) / (2 * A)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · simpa only [pow_two] using (quadratic_eq_zero_iff hA hs x).mpr (Or.inl rfl)
  · simpa only [pow_two] using (quadratic_eq_zero_iff hA hs y).mpr (Or.inr rfl)
  · dsimp [x, y]
    dsimp [discrim] at hs
    field_simp
    linear_combination hs

/-- Equal nonzero leading and constant coefficient norms force a quadratic
root into the closed unit disc, by the product of the two root norms. -/
theorem complex_quadratic_root_norm_le_one (A B C : ℂ) (hA : A ≠ 0)
    (hC : ‖C‖ = ‖A‖) :
    ∃ x : ℂ, ‖x‖ ≤ 1 ∧ A * x ^ 2 + B * x + C = 0 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := complex_quadratic_roots_product A B C hA
  have hp : ‖x‖ * ‖y‖ = 1 := by
    rw [← norm_mul, hxy, norm_div, hC, div_self (norm_ne_zero_iff.mpr hA)]
  by_cases hn : ‖x‖ ≤ 1
  · exact ⟨x, hn, hx⟩
  · refine ⟨y, ?_, hy⟩
    have hxgt := lt_of_not_ge hn
    by_contra hygt
    have hygt' := lt_of_not_ge hygt
    nlinarith

end MCWDClassification
