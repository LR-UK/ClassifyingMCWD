module
public import MCWDClassification.Prop52ExponentialNormalization
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification
set_option backward.isDefEq.respectTransparency false

/-- A bounded additive error in a divergent denominator gives asymptotic
ratio one. This is the numerical consequence of the Teichmuller modulus
comparison in Proposition 5.2, not a proof of that geometric comparison. -/
theorem prop52_ratio_one_of_bounded_error
    (A B : ℕ → ℝ) (hB : Tendsto B atTop atTop)
    (C : ℝ) (hbound : ∀ᶠ n in atTop, |A n - B n| ≤ C) :
    Tendsto (fun n => A n / B n) atTop (𝓝 1) := by
  have hpos : ∀ᶠ n in atTop, 0 < B n := hB.eventually (eventually_gt_atTop 0)
  have hquot : Tendsto (fun n => C / B n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hB)
  have herr : Tendsto (fun n => ‖(A n - B n) / B n‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hquot
    filter_upwards [hpos, hbound] with n hn hb
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn]
    exact div_le_div_of_nonneg_right hb hn.le
  have hsmall : Tendsto (fun n => (A n - B n) / B n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herr
  have hsum : Tendsto (fun n => (A n - B n) / B n + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using hsmall.add_const 1
  apply hsum.congr'
  filter_upwards [hpos] with n hn
  field_simp [hn.ne']
  ring

/-- The exact scalar used to replace temporary denominator 2*pi/t_n by
|log r_n|. A bounded modulus error and divergence suffice. -/
theorem prop52_period_log_scale_tendsto_one
    (t L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (C : ℝ) (hbound : ∀ᶠ n in atTop, |2 * Real.pi / t n - L n| ≤ C) :
    Tendsto (fun n => t n * L n / (2 * Real.pi)) atTop (𝓝 1) := by
  have hratio := prop52_ratio_one_of_bounded_error (fun n => 2 * Real.pi / t n)
    L hL C hbound
  have hinv := hratio.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  simpa only [inv_one, inv_div, div_div_eq_mul_div, mul_comm] using hinv

/-- Changing from the temporary exponential denominator to the paper's
logarithmic denominator preserves local uniform convergence. The scalar
ratio tending to one itself makes cancellation valid eventually. -/
theorem prop52_logarithmic_denominator_change
    {X : Type*} [TopologicalSpace X] (t L : ℕ → ℝ) (v : ℕ → X → ℝ)
    (h : X → ℝ) (hh : Continuous h)
    (hscaled : TendstoLocallyUniformly (fun n x => t n * v n x / (2 * Real.pi)) h atTop)
    (hratio : Tendsto (fun n => t n * L n / (2 * Real.pi)) atTop (𝓝 1)) :
    TendstoLocallyUniformly (fun n x => v n x / L n) h atTop := by
  have hconst : TendstoLocallyUniformly (fun n (_ : X) => t n * L n / (2 * Real.pi))
      (fun _ => (1 : ℝ)) atTop := hratio.tendstoUniformly_const.tendstoLocallyUniformly
  have hdiv := hscaled.div₀ hconst hh continuous_const (fun _ => one_ne_zero)
  have hdiv' : TendstoLocallyUniformly
      (fun n x => (t n * v n x / (2 * Real.pi)) / (t n * L n / (2 * Real.pi))) h atTop := by
    change TendstoLocallyUniformly
      (fun n x => (t n * v n x / (2 * Real.pi)) / (t n * L n / (2 * Real.pi)))
      (fun x => h x / 1) atTop at hdiv
    exact hdiv.congr_right (fun x => div_one (h x))
  apply hdiv'.congr_inseparable
  have hnonzero : ∀ᶠ n in atTop, t n * L n / (2 * Real.pi) ≠ 0 :=
    hratio.eventually (isClosed_singleton.isOpen_compl.mem_nhds (by simp))
  filter_upwards [hnonzero] with n hn
  intro x
  apply Inseparable.of_eq
  have ht : t n ≠ 0 := by
    intro he
    simp only [he, zero_mul, zero_div, ne_eq, not_true_eq_false] at hn
  have hL : L n ≠ 0 := by
    intro he
    simp only [he, mul_zero, zero_div, ne_eq, not_true_eq_false] at hn
  field_simp [ht, hL]

end MCWDClassification