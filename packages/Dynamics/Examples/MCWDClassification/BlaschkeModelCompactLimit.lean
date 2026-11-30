module
public import MCWDClassification.BlaschkeModelFamily
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

private theorem modelBlaschkeEval_den_ne_zero_of_param_closed
    {a : ℝ} (ha : a ∈ Icc 0 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 + (a : ℂ) * z ≠ 0 := by
  have hn : ‖(a : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha.2).trans_lt hz
  intro h
  have heq : (a : ℂ) * z = -1 := by linear_combination h
  rw [heq] at hn
  norm_num at hn

/-- The source family tends uniformly to the identity on each smaller
closed disc, including along the parameter choices of its induction. -/
theorem modelBlaschkeEval_tendstoUniformlyOn {r : ℝ} (hr : r < 1) :
    TendstoUniformlyOn modelBlaschkeEval id (𝓝[Icc 0 1] 1) (closedBall (0 : ℂ) r) := by
  have hc : ContinuousOn (fun p : ℝ × ℂ => modelBlaschkeEval p.1 p.2)
      (Icc 0 1 ×ˢ closedBall 0 r) := by
    intro p hp
    have hd := modelBlaschkeEval_den_ne_zero_of_param_closed hp.1
      ((mem_closedBall_zero_iff.mp hp.2).trans_lt hr)
    apply ContinuousAt.continuousWithinAt
    unfold modelBlaschkeEval
    fun_prop
  have hu := (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r)).uniformContinuousOn_of_continuous hc
  have ht := UniformContinuousOn.tendstoUniformlyOn (F := modelBlaschkeEval)
    (V := closedBall (0 : ℂ) r) hu (show (1 : ℝ) ∈ Icc 0 1 by simp)
  apply ht.congr_right
  intro z hz
  have hz1 : 1 + z ≠ 0 := by
    simpa using modelBlaschkeEval_den_ne_zero_of_param_closed
      (show (1 : ℝ) ∈ Icc 0 1 by simp)
      ((mem_closedBall_zero_iff.mp hz).trans_lt hr)
  change modelBlaschkeEval 1 z = z
  simp only [modelBlaschkeEval, Complex.ofReal_one, one_mul]
  rw [add_comm z 1, mul_div_cancel_right₀ z hz1]

/-- The injectivity assertion used when choosing the next parameter in
Proposition 7.1. Reuses the shared near-identity univalence estimate. -/
theorem modelBlaschkeEval_eventually_injOn_closedBall {r : ℝ} (hr : r < 1) :
    ∀ᶠ a in 𝓝[Ioo 0 1] 1, InjOn (modelBlaschkeEval a) (closedBall (0 : ℂ) r) := by
  let R := (1 + r) / 2
  let t := (1 - r) / 2
  let δ := (1 - r) / 8
  have ht : 0 < t := by dsimp [t]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδt : 2 * δ < t := by dsimp [δ, t]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hlim := modelBlaschkeEval_tendstoUniformlyOn hR
  have hclose := Metric.tendstoUniformlyOn_iff.mp hlim δ hδ
  have hclose' : ∀ᶠ a in 𝓝[Ioo 0 1] 1,
      ∀ z ∈ closedBall (0 : ℂ) R, dist z (modelBlaschkeEval a z) < δ :=
    hclose.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
  filter_upwards [hclose', self_mem_nhdsWithin] with a ha ha01
  have haa : |a| < 1 := by simpa only [abs_of_pos ha01.1] using ha01.2
  apply FunctionTheory.injOn_of_close_to_id (U := closedBall (0 : ℂ) R)
    ht hδt ?_ ((modelBlaschkeEval_analyticOnNhd haa).differentiableOn.mono ?_) ?_
  · intro x hx y hy
    apply mem_closedBall.mpr
    have hxy := mem_ball.mp hy
    have hx0 := mem_closedBall.mp hx
    have htri := dist_triangle y x (0 : ℂ)
    dsimp [t] at hxy
    dsimp [R]
    linarith
  · exact fun z hz => mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz).trans hR.le)
  · intro z hz
    simpa only [id_eq, dist_comm] using (ha z hz).le

end MCWDClassification
