module
public import MCWDClassification.FiniteLayerBankCircleBudget
@[expose] public section
noncomputable section
open Set Function
open scoped ENNReal BigOperators
namespace MCWDClassification
/-- Exact dictionary for the ALREADY-SUMMED actual metric factory RHS.
No individual bank bounds or new geometric input is needed; both literal
semicircle copies and the original finite P are preserved. -/
theorem finite_level_summed_bank_circle_budget_eq_ofReal
    {M : ℕ} (Z : Fin M → Finset ℂ) (P : ℝ≥0∞) (hP : P ≠ ∞)
    (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    P+(M : ℝ≥0∞)*ENNReal.ofReal ε+
      (∑ k : Fin M,∑ _p ∈ Z k,∑ _s : Bool,ENNReal.ofReal (4*Real.pi*ρ)) =
      ENNReal.ofReal (P.toReal+(M : ℝ)*ε+
        (8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ) := by
  classical
  have hM : 0 ≤ (M : ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hC : 0 ≤ (8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ := by positivity
  rw [finite_level_two_semicircle_cost Z ρ hρ,
    ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg hM) hC,
    ENNReal.ofReal_add ENNReal.toReal_nonneg hM,ENNReal.ofReal_toReal hP,
    ENNReal.ofReal_mul (Nat.cast_nonneg M),ENNReal.ofReal_natCast]
end MCWDClassification
