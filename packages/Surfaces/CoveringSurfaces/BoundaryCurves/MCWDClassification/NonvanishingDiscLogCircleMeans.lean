module
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex MeasureTheory
open scoped Topology Real ENNReal
namespace MCWDClassification

/-- A bounded zero-free analytic function has an EXACT finite logarithmic
circle integral at every radius. This is the native harmonic/Jensen mean
identity; neither boundary limits nor their nullity are assumed. -/
theorem nonvanishing_disc_negLog_circle_lintegral
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1,f z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1,‖f z‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫⁻ θ in Ioc (0 : ℝ) (2*π),ENNReal.ofReal (-Real.log ‖f (circleMap 0 r θ)‖)) =
      ENNReal.ofReal (-(2*π)*Real.log ‖f 0‖) := by
  have hmaps (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos hr]
    exact hr1
  have hcont : Continuous (fun θ : ℝ => -Real.log ‖f (circleMap 0 r θ)‖) := by
    have hh := hf.continuousOn.comp_continuous (continuous_circleMap 0 r) hmaps
    exact (hh.norm.log (fun θ => norm_ne_zero_iff.mpr (hne _ (hmaps θ)))).neg
  have hnonneg (θ : ℝ) : 0 ≤ -Real.log ‖f (circleMap 0 r θ)‖ :=
    neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hb _ (hmaps θ)))
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
    rw [abs_of_pos hr]
    exact closedBall_subset_ball hr1
  have ha : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |r|) :=
    (hf.analyticOnNhd isOpen_ball).mono hsub
  have hm : Real.circleAverage (fun z => Real.log ‖f z‖) 0 r = Real.log ‖f 0‖ :=
    ha.circleAverage_log_norm_of_ne_zero (fun z hz => hne z (hsub hz))
  have hInt : (∫ θ in (0 : ℝ)..2*π,Real.log ‖f (circleMap 0 r θ)‖) =
      (2*π)*Real.log ‖f 0‖ := by
    unfold Real.circleAverage at hm
    simp only [smul_eq_mul] at hm
    have hh : (∫ θ in (0 : ℝ)..2*π,Real.log ‖f (circleMap 0 r θ)‖)/(2*π) =
        Real.log ‖f 0‖ := by simpa only [div_eq_inv_mul] using hm
    exact ((div_eq_iff Real.two_pi_pos.ne').mp hh).trans (mul_comm _ _)
  have hIntNeg : (∫ θ in (0 : ℝ)..2*π,-Real.log ‖f (circleMap 0 r θ)‖) =
      -(2*π)*Real.log ‖f 0‖ := by
    rw [intervalIntegral.integral_neg,hInt]
    ring
  have hIntμ : (∫ θ in Ioc (0 : ℝ) (2*π),-Real.log ‖f (circleMap 0 r θ)‖) =
      -(2*π)*Real.log ‖f 0‖ := by
    rw [←intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hIntNeg
  rw [←ofReal_integral_eq_lintegral_ofReal (hcont.intervalIntegrable 0 (2*π)).1
    (.of_forall hnonneg),hIntμ]

end MCWDClassification
