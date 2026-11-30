module
public import MCWDClassification.BolschLengthAreaGoodRadii
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace MCWDClassification

/-- Cofinal length/area-ratio subsequence, following Bolsch's fixed-anchor
primitive argument. The exceptional property `P` may exclude any null set.
This is the complete calculus conclusion; actual moving-domain area and
relative-length identities remain separate geometric inputs. -/
theorem bolsch_length_area_ratio_subsequence {I L : ℝ → ℝ} {P : ℝ → Prop}
    {a : ℝ} (hI : Monotone I) (ha : 0 < a) (hIa : 0 < I a)
    (hL : ∀ r ≥ a, 0 ≤ L r)
    (hcs : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv I t)
    (hP : ∀ᵐ t : ℝ, P t) :
    ∃ r : ℕ → ℝ, (∀ n, a ≤ r n ∧ P (r n)) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n => L (r n) / I (r n)) atTop (𝓝 0) := by
  classical
  have hex (n : ℕ) : ∃ r : ℝ, (n : ℝ) ≤ r ∧ a ≤ r ∧ P r ∧
      L r / I r < 1 / ((n : ℝ) + 1) :=
    bolsch_exists_large_small_length_area_ratio hI ha hIa hcs hP (by positivity) n
  choose r hr hra hrP hratio using hex
  refine ⟨r, fun n => ⟨hra n, hrP n⟩, ?_, ?_⟩
  · exact tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  · apply squeeze_zero (fun n =>
      div_nonneg (hL (r n) (hra n)) (hIa.trans_le (hI (hra n))).le)
      (fun n => (hratio n).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Bolsch's cofinal ratio subsequence can avoid an arbitrary set of zero
Lebesgue measure, in particular every prescribed countable set of bad radii. -/
theorem bolsch_length_area_ratio_subsequence_avoiding_null {I L : ℝ → ℝ}
    {a : ℝ} (hI : Monotone I) (ha : 0 < a) (hIa : 0 < I a)
    (hL : ∀ r ≥ a, 0 ≤ L r)
    (hcs : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv I t)
    (N : Set ℝ) (hN : volume N = 0) :
    ∃ r : ℕ → ℝ, (∀ n, a ≤ r n ∧ r n ∉ N) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n => L (r n) / I (r n)) atTop (𝓝 0) := by
  have hP : ∀ᵐ t : ℝ, t ∉ N := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hN
  exact bolsch_length_area_ratio_subsequence hI ha hIa hL hcs hP

end MCWDClassification
