module
public import MCWDClassification.LocalPowerClosedPreimage
public import MCWDClassification.ProperDiscFibreNeighborhoods
public import MCWDClassification.BlaschkeModelStepChoice

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Local nonconstancy at the model critical point follows from its
singleton critical-value fibre. -/
theorem modelBlaschke_not_constant_germ_at_critical
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ¬ ∃ v : ℂ, modelBlaschkeEval a =ᶠ[𝓝 (modelBlaschkeCritical a : ℂ)] (fun _ => v) := by
  rintro ⟨v, hv⟩
  have hcv : modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) = v := hv.self_of_nhds
  have hcD : (modelBlaschkeCritical a : ℂ) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (modelBlaschkeCritical_norm_lt_one ha ha1)
  have hs : ({(modelBlaschkeCritical a : ℂ)} : Set ℂ) ∈
      𝓝 (modelBlaschkeCritical a : ℂ) := by
    filter_upwards [hv, isOpen_ball.mem_nhds hcD] with z hz hzD
    apply mem_singleton_iff.mpr
    exact (modelBlaschkeCritical_fibre ha ha1 (mem_ball_zero_iff.mp hzD).le).mp
      (hz.trans hcv.symm)
  exact (finite_singleton _).not_infinite (infinite_of_mem_nhds _ hs)

/-- Arbitrarily small critical-value discs have a full preimage that is
a closed topological disc. This instantiates the local-power and properness
arguments for the actual family of Proposition 7.1. -/
theorem exists_model_critical_closed_disc_preimage
    {a η : ℝ} (ha : 0 < a) (ha1 : a < 1) (hη : 0 < η) :
    ∃ ε ρ : ℝ, 0 < ε ∧ ε < η ∧ 0 < ρ ∧
      closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε ⊆ ball 0 1 ∧
      Nonempty (closedBall (0 : ℂ) ρ ≃ₜ
        ↥(ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹'
          closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε)) := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  have hcD : (modelBlaschkeCritical a : ℂ) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (modelBlaschkeCritical_norm_lt_one ha ha1)
  obtain ⟨n, e, hn, hc, hec, heq⟩ := exists_local_power_coordinate
    (modelBlaschkeEval a) (modelBlaschkeCritical a : ℂ)
    (modelBlaschkeEval_analyticOnNhd haa _ (ball_subset_closedBall hcD))
    (modelBlaschke_not_constant_germ_at_critical ha ha1)
  let E := e.restr (ball (0 : ℂ) 1)
  have hEs : E.source = e.source ∩ ball (0 : ℂ) 1 := e.restr_source' _ isOpen_ball
  have hcE : (modelBlaschkeCritical a : ℂ) ∈ E.source := by
    rw [hEs]
    exact ⟨hc, hcD⟩
  have hED : E.source ⊆ ball (0 : ℂ) 1 := by rw [hEs]; exact inter_subset_right
  have hEq : ∀ z ∈ E.source, modelBlaschkeEval a z =
      modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) + (E z) ^ n := by
    intro z hz
    exact heq z ((hEs ▸ hz).1)
  obtain ⟨δ, hδ, hδD, hcontrol⟩ := exists_model_critical_preimage_subset
    ha ha1 E.open_source hcE
  obtain ⟨ε, ρ, hε, hεbound, hρ, hhomeo⟩ := local_power_closed_preimage_disc
    (modelBlaschkeEval a) (modelBlaschkeCritical a : ℂ) n E hn hcE hec hED hEq
    hδ (lt_min hη hδ) hcontrol
  refine ⟨ε, ρ, hε, hεbound.trans_le (min_le_left _ _), hρ, ?_, hhomeo⟩
  exact (closedBall_subset_closedBall (hεbound.trans_le (min_le_right _ _)).le).trans hδD

/-- The new deleted disc can simultaneously have a topological-disc full
preimage and avoid the image of the whole inner disc, as required in the
recursive step of Proposition 7.1. -/
theorem exists_model_critical_deleted_disc
    {a r η : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : r < 1)
    (hc : r < ‖(modelBlaschkeCritical a : ℂ)‖) (hη : 0 < η) :
    ∃ ε ρ : ℝ, 0 < ε ∧ ε < η ∧ 0 < ρ ∧
      closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε ⊆ ball 0 1 ∧
      Disjoint (closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε)
        (modelBlaschkeEval a '' closedBall (0 : ℂ) r) ∧
      Nonempty (closedBall (0 : ℂ) ρ ≃ₜ
        ↥(ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹'
          closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε)) := by
  obtain ⟨s, hs, _, hsep⟩ := exists_model_critical_value_disc ha ha1 hr hc
  obtain ⟨ε, ρ, hε, hεbound, hρ, hεD, hhomeo⟩ :=
    exists_model_critical_closed_disc_preimage ha ha1 (lt_min hη hs)
  refine ⟨ε, ρ, hε, hεbound.trans_le (min_le_left _ _), hρ, hεD, ?_, hhomeo⟩
  exact hsep.mono_left (closedBall_subset_closedBall
    (hεbound.trans_le (min_le_right _ _)).le)

end MCWDClassification
