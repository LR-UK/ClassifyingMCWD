module
public import MCWDClassification.BlaschkeModelFamily
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The critical point displayed in the proof of Proposition 7.1. -/
def modelBlaschkeCritical (a : ℝ) : ℝ := (-1 + Real.sqrt (1 - a ^ 2)) / a

theorem modelBlaschkeCritical_mem_interval {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    -1 < modelBlaschkeCritical a ∧ modelBlaschkeCritical a < 0 := by
  have hs : 0 ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hs1 : Real.sqrt (1 - a ^ 2) < 1 := by nlinarith
  have hsa : 1 - a < Real.sqrt (1 - a ^ 2) := by nlinarith
  constructor
  · rw [modelBlaschkeCritical, lt_div_iff₀ ha]
    linarith
  · rw [modelBlaschkeCritical, div_lt_iff₀ ha]
    linarith

/-- The quadratic critical equation used with the explicit derivative formula. -/
theorem modelBlaschkeCritical_equation {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    a * modelBlaschkeCritical a ^ 2 + 2 * modelBlaschkeCritical a + a = 0 := by
  have hs2 := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 by nlinarith)
  unfold modelBlaschkeCritical
  field_simp
  nlinarith

theorem modelBlaschkeCritical_isCritical {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    deriv (modelBlaschkeEval a) (modelBlaschkeCritical a : ℂ) = 0 := by
  have hac : |a| < 1 := by rwa [abs_of_pos ha]
  obtain ⟨hc0, hc1⟩ := modelBlaschkeCritical_mem_interval ha ha1
  have hcnorm : ‖(modelBlaschkeCritical a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hc1]
    linarith
  rw [(modelBlaschkeEval_hasDerivAt hac hcnorm).deriv]
  have he : (a : ℂ) * (modelBlaschkeCritical a : ℂ) ^ 2 +
      2 * (modelBlaschkeCritical a : ℂ) + a = 0 := by
    exact_mod_cast modelBlaschkeCritical_equation ha ha1
  rw [he, zero_div]

/-- The source critical point tends to the boundary point -1. -/
theorem modelBlaschkeCritical_tendsto :
    Tendsto modelBlaschkeCritical (𝓝 1) (𝓝 (-1)) := by
  have h : ContinuousAt modelBlaschkeCritical 1 := by
    unfold modelBlaschkeCritical
    fun_prop (disch := norm_num)
  simpa [modelBlaschkeCritical] using h.tendsto

/-- The critical point lies strictly inside the disc. -/
theorem modelBlaschkeCritical_norm_lt_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ‖(modelBlaschkeCritical a : ℂ)‖ < 1 := by
  obtain ⟨hc0, hc1⟩ := modelBlaschkeCritical_mem_interval ha ha1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hc1]
  linarith

/-- The critical value has only its critical point in its disc fibre,
as used when choosing the small deleted disc in Proposition 7.1. -/
theorem modelBlaschkeCritical_fibre {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    modelBlaschkeEval a z = modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) ↔
      z = (modelBlaschkeCritical a : ℂ) := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  have hc := modelBlaschkeCritical_norm_lt_one ha ha1
  rw [modelBlaschkeEval_eq_iff haa hz hc.le]
  have he : (a : ℂ) * (modelBlaschkeCritical a : ℂ) ^ 2 +
      2 * (modelBlaschkeCritical a : ℂ) + a = 0 := by
    exact_mod_cast modelBlaschkeCritical_equation ha ha1
  constructor
  · rintro (h | h)
    · exact h
    · have hm : (1 + (a : ℂ) * (modelBlaschkeCritical a : ℂ)) *
          (z - (modelBlaschkeCritical a : ℂ)) = 0 := by
        linear_combination h - he
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
        (modelBlaschkeEval_den_ne_zero haa hc.le))
  · exact Or.inl

/-- The explicit critical value, hence its boundary convergence. -/
theorem modelBlaschkeCritical_value {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) =
      -(modelBlaschkeCritical a : ℂ) ^ 2 := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  have hc := modelBlaschkeCritical_norm_lt_one ha ha1
  have he : (a : ℂ) * (modelBlaschkeCritical a : ℂ) ^ 2 +
      2 * (modelBlaschkeCritical a : ℂ) + a = 0 := by
    exact_mod_cast modelBlaschkeCritical_equation ha ha1
  apply (div_eq_iff (modelBlaschkeEval_den_ne_zero haa hc.le)).2
  linear_combination (modelBlaschkeCritical a : ℂ) * he

theorem modelBlaschkeCritical_value_tendsto :
    Tendsto (fun a => modelBlaschkeEval a (modelBlaschkeCritical a : ℂ))
      (𝓝[Ioo 0 1] 1) (𝓝 (-1)) := by
  have ht : Tendsto (fun a => (modelBlaschkeCritical a : ℂ)) (𝓝 1) (𝓝 (-1)) := by
    have hcast : ContinuousAt (fun x : ℝ => (x : ℂ)) (-1) :=
      Complex.continuous_ofReal.continuousAt
    simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one] using
      hcast.tendsto.comp modelBlaschkeCritical_tendsto
  have hpoly : Tendsto (fun a => -(modelBlaschkeCritical a : ℂ) ^ 2)
      (𝓝[Ioo 0 1] 1) (𝓝 (-1)) := by
    simpa using (ht.pow 2).neg.mono_left nhdsWithin_le_nhds
  apply hpoly.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (modelBlaschkeCritical_value ha.1 ha.2).symm

end MCWDClassification
