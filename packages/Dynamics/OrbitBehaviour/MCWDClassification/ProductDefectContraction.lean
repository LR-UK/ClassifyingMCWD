module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
open Filter Finset
open scoped Topology BigOperators
namespace MCWDClassification

/-- The chain-rule product is bounded by the exponential of minus the
accumulated distortion defect. -/
theorem prod_le_exp_neg_sum_defects (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (∏ i ∈ range n, a i) ≤ Real.exp (-(∑ i ∈ range n, (1 - a i))) := by
  calc
    (∏ i ∈ range n, a i) ≤ ∏ i ∈ range n, Real.exp (a i - 1) := by
      apply Finset.prod_le_prod₀ (fun i _ => ha i)
      intro i _
      have h := Real.add_one_le_exp (a i - 1)
      linarith
    _ = Real.exp (∑ i ∈ range n, (a i - 1)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ i ∈ range n, (1 - a i))) := by
      congr 1
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Divergent distortion defects force the finite chain-rule products to zero. -/
theorem prod_tendsto_zero_of_defect_sums_tendsto_top
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hdiv : Tendsto (fun n => ∑ i ∈ range n, (1 - a i)) atTop atTop) :
    Tendsto (fun n => ∏ i ∈ range n, a i) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => Finset.prod_nonneg (fun i _ => ha i))
    (fun n => prod_le_exp_neg_sum_defects a ha n)

end MCWDClassification
