module
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace MCWDClassification

/-- The elementary one-layer inequality used in Ahlfors (1935), §7, p.163.
A and B are the target and test-region areas; a and b are the respective
intersections with one sheet. Both the sheet and its complement are counted. -/
theorem ahlfors_layer_fraction_difference
    {A B a b : ℝ} (hB : 0 < B) (hBA : B ≤ A)
    (ha : 0 ≤ a) (haA : a ≤ A) (hb : 0 ≤ b) (hbB : b ≤ B)
    (hba : b ≤ a) (hcomp : B - b ≤ A - a) :
    |a / A - b / B| ≤ min a (A - a) / B := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have hsmall : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → y ≤ x →
      |x / A - y / B| ≤ x / B := by
    intro x y hx hy hyx
    have hxAB : x / A ≤ x / B := div_le_div_of_nonneg_left hx hB hBA
    have hyB : 0 ≤ y / B := div_nonneg hy hB.le
    have hxA : 0 ≤ x / A := div_nonneg hx hA.le
    have hyxB : y / B ≤ x / B := div_le_div_of_nonneg_right hyx hB.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hleft := hsmall ha hb hba
  have hright := hsmall (sub_nonneg.mpr haA) (sub_nonneg.mpr hbB) hcomp
  have heq : (A - a) / A - (B - b) / B = -(a / A - b / B) := by
    rw [sub_div, sub_div, div_self hA.ne', div_self hB.ne']
    ring
  rw [heq, abs_neg] at hright
  by_cases hh : a ≤ A - a
  · simpa only [min_eq_left hh] using hleft
  · simpa only [min_eq_right (le_of_not_ge hh)] using hright

/-- The one-layer estimate for actual measurable subsets of a finite-area
base region. This supplies the area algebra of Ahlfors §7; no isoperimetric
or boundary-length conclusion is assumed or asserted here. -/
theorem ahlfors_measurable_layer_mean_difference
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V J W : Set X} (hVfin : μ V ≠ ∞) (hJ : J ⊆ V) (hW : W ⊆ V)
    (hmW : MeasurableSet W) (hJpos : 0 < μ.real J) :
    |μ.real W / μ.real V - μ.real (J ∩ W) / μ.real J| ≤
      min (μ.real W) (μ.real (V \ W)) / μ.real J := by
  have hJfin := measure_ne_top_of_subset hJ hVfin
  have hWfin := measure_ne_top_of_subset hW hVfin
  have hdiff := measureReal_inter_add_sdiff (μ := μ) (s := V) hmW hVfin
  rw [inter_eq_right.mpr hW] at hdiff
  have hJdiff := measureReal_inter_add_sdiff (μ := μ) (s := J) hmW hJfin
  have hcomp : μ.real (J \ W) ≤ μ.real (V \ W) :=
    measureReal_mono (sdiff_subset_sdiff_left hJ) (measure_ne_top_of_subset sdiff_subset hVfin)
  have h := ahlfors_layer_fraction_difference hJpos
    (measureReal_mono hJ hVfin) (measureReal_nonneg) (measureReal_mono hW hVfin)
    (measureReal_nonneg) (measureReal_mono inter_subset_left hJfin)
    (measureReal_mono inter_subset_right hWfin) (by linarith)
  have heq : μ.real V - μ.real W = μ.real (V \ W) := by linarith
  simpa only [heq] using h

/-- Summation of the actual one-sheet estimates, as in Ahlfors §7, pp.163--164.
The explicit local premise is the relative separator estimate for EACH layer;
it remains a geometric obligation in the eventual analytic application. -/
theorem ahlfors_finite_layers_mean_difference
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    {V J : Set X} (hVfin : μ V ≠ ∞) (hJ : J ⊆ V) (hJpos : 0 < μ.real J)
    (s : Finset ι) (W : ι → Set X) (L : ι → ℝ) (K : ℝ)
    (hW : ∀ i ∈ s, W i ⊆ V) (hmW : ∀ i ∈ s, MeasurableSet (W i))
    (hseparator : ∀ i ∈ s, min (μ.real (W i)) (μ.real (V \ W i)) ≤ K * L i) :
    |(∑ i ∈ s, μ.real (W i)) / μ.real V -
      (∑ i ∈ s, μ.real (J ∩ W i)) / μ.real J| ≤
      K / μ.real J * ∑ i ∈ s, L i := by
  calc
    _ = |∑ i ∈ s, (μ.real (W i) / μ.real V - μ.real (J ∩ W i) / μ.real J)| := by
      rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ ∑ i ∈ s, |μ.real (W i) / μ.real V - μ.real (J ∩ W i) / μ.real J| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, K * L i / μ.real J := by
      apply Finset.sum_le_sum
      intro i hi
      exact (ahlfors_measurable_layer_mean_difference μ hVfin hJ (hW i hi)
        (hmW i hi) hJpos).trans
        (div_le_div_of_nonneg_right (hseparator i hi) hJpos.le)
    _ = K / μ.real J * ∑ i ∈ s, L i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end MCWDClassification
