module
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section
namespace MCWDClassification

/-- Comparison-test step in Proposition 3.3, lines 580–582.
The geometric exponential bounds are proved separately; no geometric
hypothesis is silently assumed as an axiom. -/
theorem summable_iff_of_two_sided_bounds {a b : ℕ → ℝ} {C D : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hab : ∀ n, a n ≤ C * b n) (hba : ∀ n, b n ≤ D * a n) :
    Summable a ↔ Summable b := by
  constructor
  · intro h
    exact Summable.of_nonneg_of_le hb hba (h.mul_left D)
  · intro h
    exact Summable.of_nonneg_of_le ha hab (h.mul_left C)

/-- Pointwise vanishing agrees under the same nonnegative comparisons. -/
theorem zero_iff_of_two_sided_bounds {a b : ℕ → ℝ} {C D : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hab : ∀ n, a n ≤ C * b n) (hba : ∀ n, b n ≤ D * a n) (n : ℕ) :
    a n = 0 ↔ b n = 0 := by
  constructor
  · intro hz
    have h := hba n
    rw [hz, mul_zero] at h
    exact le_antisymm h (hb n)
  · intro hz
    have h := hab n
    rw [hz, mul_zero] at h
    exact le_antisymm h (ha n)

/-- The finite-number-of-nonzero-terms step in Proposition 3.3. -/
theorem finite_nonzero_iff_of_two_sided_bounds {a b : ℕ → ℝ} {C D : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hab : ∀ n, a n ≤ C * b n) (hba : ∀ n, b n ≤ D * a n) :
    Set.Finite {n | a n ≠ 0} ↔ Set.Finite {n | b n ≠ 0} := by
  have he : {n | a n ≠ 0} = {n | b n ≠ 0} := by
    ext n
    exact not_congr (zero_iff_of_two_sided_bounds ha hb hab hba n)
  rw [he]

end MCWDClassification
