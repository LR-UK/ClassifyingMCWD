module
public import MCWDClassification.Prop52RetainedRadialEnclosingCoordinates

@[expose] public section
open Set Function Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/-- Divergence of the actual fixed-height annulus moduli forces their
positive translation periods to zero. -/
theorem prop52_period_tendsto_zero_of_modulus
    (height : ℝ) (hh : 0 < height) (t : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hmod : Tendsto (fun n => ENNReal.ofReal (height / t n)) atTop (𝓝 ⊤)) :
    Tendsto t atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : ENNReal.ofReal (height / ε) < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  filter_upwards [ht, hmod.eventually (lt_mem_nhds hb)] with n htn hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos htn]
  by_contra hnot
  have hεt : ε ≤ t n := le_of_not_gt hnot
  have hdiv : height / t n ≤ height / ε := div_le_div_of_nonneg_left hh.le hε hεt
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hdiv)) hn
end MCWDClassification

