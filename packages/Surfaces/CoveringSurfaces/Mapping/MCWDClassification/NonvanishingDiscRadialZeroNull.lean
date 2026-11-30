module
public import MCWDClassification.FatouUniformLogMeans
public import MCWDClassification.NonvanishingDiscLogCircleMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex MeasureTheory
open scoped Topology Real ENNReal
set_option maxHeartbeats 1000000
namespace MCWDClassification

/-- The zero-free bounded special case of classical radial boundary
uniqueness used in Tsuji's universal-cover boundary-null argument. Exact
logarithmic harmonic means and Fatou's lemma DERIVE nullity; no boundary
function, radial existence or null-set premise is supplied. -/
theorem nonvanishing_unit_bounded_disc_radial_zero_null
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1,f z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1,‖f z‖ ≤ 1) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),
      ¬ Tendsto (fun r : ℝ => f (r*circleMap 0 1 θ)) (𝓝[<] 1) (𝓝 0) := by
  let L : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  let ρ : ℕ → ℝ := fun n => 1-L n/2
  have hLpos (n : ℕ) : 0 < L n := pow_pos (by norm_num) n
  have hLle (n : ℕ) : L n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρ (n : ℕ) : 0 < ρ n ∧ ρ n < 1 := by
    dsimp [ρ]
    constructor <;> linarith [hLpos n,hLle n]
  have hρlim : Tendsto ρ atTop (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num : (1/2 : ℝ) < 1)).div_const 2)
      simpa only [sub_zero,zero_div,ρ,L] using hh
    · exact .of_forall (fun n => (hρ n).2)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2*π))
  let F : ℕ → ℝ → ℝ≥0∞ := fun n θ =>
    ENNReal.ofReal (-Real.log ‖f (circleMap 0 (ρ n) θ)‖)
  have hmaps (n : ℕ) (θ : ℝ) : circleMap 0 (ρ n) θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos (hρ n).1]
    exact (hρ n).2
  have hFm (n : ℕ) : AEMeasurable (F n) μ := by
    have hc := hf.continuousOn.comp_continuous (continuous_circleMap 0 (ρ n)) (hmaps n)
    exact (ENNReal.continuous_ofReal.comp
      ((hc.norm.log (fun θ => norm_ne_zero_iff.mpr (hne _ (hmaps n θ)))).neg)).measurable.aemeasurable
  have hbound (n : ℕ) : ∫⁻ θ,F n θ ∂μ ≤ ENNReal.ofReal (-(2*π)*Real.log ‖f 0‖) := by
    exact le_of_eq (nonvanishing_disc_negLog_circle_lintegral f hf hne hb (hρ n).1 (hρ n).2)
  have hFatou := ae_not_tendsto_top_of_uniform_lintegral_bound μ F hFm
    (C := ENNReal.ofReal (-(2*π)*Real.log ‖f 0‖)) ENNReal.ofReal_lt_top hbound
  filter_upwards [hFatou] with θ hθ hzero
  have hseq : Tendsto (fun n => f (circleMap 0 (ρ n) θ)) atTop (𝓝 0) := by
    simpa only [circleMap,zero_add,Complex.ofReal_one,one_mul,Function.comp_def] using hzero.comp hρlim
  have hnorm : Tendsto (fun n => ‖f (circleMap 0 (ρ n) θ)‖) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [norm_zero] using hseq.norm,
      .of_forall (fun n => norm_ne_zero_iff.mpr (hne _ (hmaps n θ)))⟩
  have hlog := Real.tendsto_log_nhdsNE_zero.comp hnorm
  have hneg := tendsto_neg_atBot_atTop.comp hlog
  exact hθ (ENNReal.tendsto_ofReal_atTop.comp hneg)

end MCWDClassification
