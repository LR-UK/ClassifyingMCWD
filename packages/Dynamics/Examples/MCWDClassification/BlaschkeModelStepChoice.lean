module
public import MCWDClassification.BlaschkeModelCriticalPoint
public import MCWDClassification.BlaschkeModelCompactLimit
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Choosing the next inner radius around the already constructed compact
holes, with both prescribed lower bounds (Proposition 7.1). -/
theorem exists_model_radius_enclosing_compact
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ ball 0 1)
    {p q : ℝ} (hp : p < 1) (hq : q < 1) :
    ∃ r : ℝ, 0 < r ∧ p < r ∧ q < r ∧ r < 1 ∧ K ⊆ ball 0 r := by
  obtain ⟨s, ⟨hs0, hs1⟩, hKs⟩ := exists_pos_lt_subset_ball
    (by norm_num : (0 : ℝ) < 1) hK.isClosed hKD
  obtain ⟨r, hsr, hr1⟩ := exists_between
    (max_lt hs1 (max_lt hp hq) : max s (max p q) < 1)
  have hs : s < r := lt_of_le_of_lt (le_max_left _ _) hsr
  have hpq : max p q < r := lt_of_le_of_lt (le_max_right _ _) hsr
  exact ⟨r, hs0.trans hs, lt_of_le_of_lt (le_max_left _ _) hpq,
    lt_of_le_of_lt (le_max_right _ _) hpq, hr1,
    hKs.trans (ball_subset_ball hs.le)⟩

/-- The parameter can be taken beyond any previous one, with the critical
point outside the chosen closed disc and injectivity on that disc. -/
theorem exists_model_parameter {r p : ℝ} (hr : r < 1) (hp : p < 1) :
    ∃ a : ℝ, 0 < a ∧ p < a ∧ a < 1 ∧
      r < ‖(modelBlaschkeCritical a : ℂ)‖ ∧
      InjOn (modelBlaschkeEval a) (closedBall (0 : ℂ) r) := by
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] 1) := right_nhdsWithin_Ioo_neBot (by norm_num)
  have ht : Tendsto (fun a => ‖(modelBlaschkeCritical a : ℂ)‖) (𝓝 1) (𝓝 1) := by
    simpa only [Complex.norm_real, norm_neg, norm_one] using modelBlaschkeCritical_tendsto.norm
  have hcrit : ∀ᶠ a in 𝓝[Ioo (0 : ℝ) 1] 1,
      r < ‖(modelBlaschkeCritical a : ℂ)‖ :=
    (ht.eventually (lt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
  have hprev : ∀ᶠ a in 𝓝[Ioo (0 : ℝ) 1] 1, p < a :=
    (lt_mem_nhds hp).filter_mono nhdsWithin_le_nhds
  have H : ∀ᶠ a in 𝓝[Ioo (0 : ℝ) 1] 1,
      0 < a ∧ p < a ∧ a < 1 ∧ r < ‖(modelBlaschkeCritical a : ℂ)‖ ∧
      InjOn (modelBlaschkeEval a) (closedBall (0 : ℂ) r) := by
    filter_upwards [self_mem_nhdsWithin, hcrit, hprev,
      modelBlaschkeEval_eventually_injOn_closedBall hr] with a ha hc hp hi
    exact ⟨ha.1, hp, ha.2, hc, hi⟩
  exact H.exists

/-- The critical value avoids the image of the closed inner disc. -/
theorem model_critical_value_notMem_inner_image
    {a r : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : r < 1)
    (hc : r < ‖(modelBlaschkeCritical a : ℂ)‖) :
    modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) ∉
      modelBlaschkeEval a '' closedBall (0 : ℂ) r := by
  rintro ⟨z, hz, he⟩
  have hzn := mem_closedBall_zero_iff.mp hz
  have hzc := (modelBlaschkeCritical_fibre ha ha1 (hzn.trans hr.le)).mp he
  exact (not_le_of_gt hc) (hzc ▸ hzn)

/-- Choose the new closed critical-value disc disjoint from the whole
compact inner image and still inside the unit disc. This gives the room
needed for the two preimage-component choices in the source induction. -/
theorem exists_model_critical_value_disc
    {a r : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : r < 1)
    (hc : r < ‖(modelBlaschkeCritical a : ℂ)‖) :
    ∃ ε : ℝ, 0 < ε ∧
      closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε ⊆ ball 0 1 ∧
      Disjoint (closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε)
        (modelBlaschkeEval a '' closedBall (0 : ℂ) r) := by
  let v := modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  have hsub : closedBall (0 : ℂ) r ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall hr.le
  have him : IsCompact (modelBlaschkeEval a '' closedBall (0 : ℂ) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((modelBlaschkeEval_analyticOnNhd haa).continuousOn.mono hsub)
  have hvD : v ∈ ball (0 : ℂ) 1 :=
    modelBlaschkeEval_mapsTo_disc haa (mem_ball_zero_iff.mpr
      (modelBlaschkeCritical_norm_lt_one ha ha1))
  have hv : v ∈ ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a '' closedBall 0 r)ᶜ :=
    ⟨hvD, model_critical_value_notMem_inner_image ha ha1 hr hc⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.inter him.isClosed.isOpen_compl) v hv
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · intro z hz
    exact (hball ((mem_closedBall.mp hz).trans_lt (half_lt_self hδ))).1
  · apply disjoint_left.mpr
    intro z hz hzI
    exact (hball ((mem_closedBall.mp hz).trans_lt (half_lt_self hδ))).2 hzI

/-- The new deleted critical-value disc has no preimage in the inner disc. -/
theorem model_critical_disc_preimage_avoids_inner
    {a r ε : ℝ}
    (hsep : Disjoint
      (closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε)
      (modelBlaschkeEval a '' closedBall (0 : ℂ) r)) :
    Disjoint ((modelBlaschkeEval a) ⁻¹'
      closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε)
      (closedBall (0 : ℂ) r) := by
  apply disjoint_left.mpr
  intro z hz hzr
  exact disjoint_left.mp hsep hz ⟨z, hzr, rfl⟩

end MCWDClassification
