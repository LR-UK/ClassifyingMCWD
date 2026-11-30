module
public import MCWDClassification.BlaschkeModelCriticalPoint
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
open Set Metric
namespace MCWDClassification

/-- The Schwarz-lemma bound used to propagate new holes away from the
inner discs while pulling them back through earlier maps in 7.1. -/
theorem modelBlaschkeEval_norm_le_norm {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖modelBlaschkeEval a z‖ ≤ ‖z‖ := by
  exact Complex.norm_le_norm_of_mapsTo_ball
    ((modelBlaschkeEval_analyticOnNhd ha).differentiableOn.mono ball_subset_closedBall)
    (fun w hw => ball_subset_closedBall (modelBlaschkeEval_mapsTo_disc ha hw))
    (modelBlaschkeEval_zero a) hz

theorem modelBlaschke_preimage_avoids_inner {a r : ℝ} (ha : |a| < 1)
    {A : Set ℂ} (hA : Disjoint A (ball (0 : ℂ) r)) :
    Disjoint (ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' A) (ball (0 : ℂ) r) := by
  apply disjoint_left.mpr
  rintro z ⟨hzD, hzf⟩ hzr
  apply disjoint_left.mp hA hzf
  exact mem_ball_zero_iff.mpr ((modelBlaschkeEval_norm_le_norm ha
    (mem_ball_zero_iff.mp hzD)).trans_lt (mem_ball_zero_iff.mp hzr))

/-- Earlier critical values lie in the old deleted target, so a new target
family disjoint from it is regular for that earlier map. -/
theorem model_critical_value_avoids_new_target
    {a : ℝ} {S T N : Set ℂ}
    (hpre : S = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' T)
    (hc : (modelBlaschkeCritical a : ℂ) ∈ S) (hd : Disjoint N T) :
    modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) ∉ N := by
  rw [hpre] at hc
  intro hn
  exact disjoint_left.mp hd hn hc.2

end MCWDClassification
