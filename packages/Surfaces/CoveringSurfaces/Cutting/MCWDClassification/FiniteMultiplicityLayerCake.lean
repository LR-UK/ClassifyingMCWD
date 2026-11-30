module
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- A FINITELY bounded extended natural count is the sum of its finite
superlevel indicators, with any extended nonnegative weight. The bound
explicitly excludes top before using toNat; N=0 and infinite weights are
retained correctly. -/
theorem bounded_enat_mul_eq_sum_superlevel_indicators
    (m : ℕ∞) (N : ℕ) (hN : m ≤ (N : ℕ∞)) (c : ℝ≥0∞) :
    (m : ℝ≥0∞) * c = ∑ n ∈ Finset.range N, if (n+1 : ℕ∞) ≤ m then c else 0 := by
  classical
  have hmfin : m ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hN
  lift m to ℕ using hmfin with k
  have hkN : k ≤ N := ENat.natCast_le_natCast.mp hN
  have hcmp (n : ℕ) : (n+1 : ℕ∞) ≤ (k : ℕ∞) ↔ n < k := by
    rw [←Nat.cast_add_one,ENat.natCast_le_natCast]
    exact (Nat.lt_iff_add_one_le : n < k ↔ n+1 ≤ k).symm
  simp_rw [hcmp]
  calc
    (k : ℝ≥0∞) * c = ∑ _n ∈ Finset.range k, c := by simp [nsmul_eq_mul]
    _ = ∑ n ∈ Finset.range k, if n < k then c else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (ite_eq_left (Finset.mem_range.mp hn)).symm
    _ = ∑ n ∈ Finset.range N, if n < k then c else 0 := by
      apply Finset.sum_subset (Finset.range_mono hkN)
      intro n _ hn
      exact ite_eq_right (fun h => hn (Finset.mem_range.mpr h))

/-- Finite layer-cake accounting for a bounded ENat-valued measurable
count, using its canonical measurable ENNReal coercion. This is only an
integral identity for measurable level sets, not geometric sheet data. -/
theorem lintegral_bounded_enat_mul_eq_sum_superlevels
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : X → ℕ∞) (hm : Measurable (fun x => (m x : ℝ≥0∞)))
    (N : ℕ) (hN : ∀ x, m x ≤ (N : ℕ∞))
    (σ : X → ℝ≥0∞) (hσ : Measurable σ) :
    (∫⁻ x, (m x : ℝ≥0∞) * σ x ∂μ) =
      ∑ n ∈ Finset.range N, ∫⁻ x in {x | (n+1 : ℕ∞) ≤ m x}, σ x ∂μ := by
  classical
  have hlevels (n : ℕ) : MeasurableSet {x | (n+1 : ℕ∞) ≤ m x} := by
    have heq : {x | (n+1 : ℕ∞) ≤ m x} =
        {x | ((n+1 : ℕ∞) : ℝ≥0∞) ≤ (m x : ℝ≥0∞)} := by
      ext x
      exact ENat.toENNReal_le.symm
    rw [heq]
    exact measurableSet_le measurable_const hm
  calc
    _ = ∫⁻ x, ∑ n ∈ Finset.range N, {x | (n+1 : ℕ∞) ≤ m x}.indicator σ x ∂μ := by
      apply lintegral_congr
      intro x
      simpa only [indicator_apply,mem_ofPred_eq] using bounded_enat_mul_eq_sum_superlevel_indicators (m x) N (hN x) (σ x)
    _ = ∑ n ∈ Finset.range N, ∫⁻ x, {x | (n+1 : ℕ∞) ≤ m x}.indicator σ x ∂μ :=
      lintegral_finsetSum (Finset.range N) (fun n _ => hσ.indicator (hlevels n))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      exact lintegral_indicator (hlevels n) σ

/-- The same finite layer-cake identity starting from an ordinary
measurable ENat-valued function. The canonical coercion is measurable
because ENat is a countable measurable-singleton space. -/
theorem lintegral_bounded_measurable_enat_mul_eq_sum_superlevels
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : X → ℕ∞) (hm : Measurable m) (N : ℕ) (hN : ∀ x, m x ≤ (N : ℕ∞))
    (σ : X → ℝ≥0∞) (hσ : Measurable σ) :
    (∫⁻ x, (m x : ℝ≥0∞) * σ x ∂μ) =
      ∑ n ∈ Finset.range N, ∫⁻ x in {x | (n+1 : ℕ∞) ≤ m x}, σ x ∂μ := by
  have hcoe : Measurable ENat.toENNReal := measurable_of_countable _
  exact lintegral_bounded_enat_mul_eq_sum_superlevels μ m (hcoe.comp hm) N hN σ hσ
end MCWDClassification