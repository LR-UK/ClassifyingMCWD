module
public import MCWDClassification.BlaschkeModelDomainRegularity
public import MCWDClassification.BlaschkeModelDomainCoverings

@[expose] public section
open Set Metric
namespace MCWDClassification.ModelInfiniteHoleData

theorem closure_domain_subset_closedBall (D : ModelInfiniteHoleData) (n : ℕ) :
    closure (D.domain n) ⊆ closedBall (0 : ℂ) 1 :=
  closure_minimal ((D.domain_subset_disc n).trans ball_subset_closedBall) isClosed_closedBall

/-- The source compact sets map forwards under the actual holomorphic
model. Continuity is required only near the closed unit disc. -/
theorem mapsTo_closure_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    MapsTo (modelBlaschkeEval (D.parameter n)) (closure (D.domain n))
      (closure (D.domain (n + 1))) := by
  have haa : |D.parameter n| < 1 := by
    simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2
  intro z hz
  have hc : ContinuousAt (modelBlaschkeEval (D.parameter n)) z :=
    (modelBlaschkeEval_analyticOnNhd haa z (D.closure_domain_subset_closedBall n hz)).continuousAt
  exact hc.continuousWithinAt.mem_closure hz (D.mapsTo_domain n)

/-- The actual compact boundaries satisfy the frontier hypothesis of the
WanderingDynamics realisation theorem. Inside the disc this is the exact
preimage identity; on the unit circle it is the Blaschke boundary identity. -/
theorem mapsTo_frontier_closure_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    MapsTo (modelBlaschkeEval (D.parameter n)) (frontier (closure (D.domain n)))
      (frontier (closure (D.domain (n + 1)))) := by
  have haa : |D.parameter n| < 1 := by
    simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2
  intro z hz
  have hzcl : z ∈ closure (D.domain n) := by simpa only [closure_closure] using hz.1
  have hzout : z ∉ D.domain n := by
    rw [← D.interior_closure_domain n]
    exact hz.2
  refine ⟨?_, ?_⟩
  · simpa only [closure_closure] using D.mapsTo_closure_domain n hzcl
  · rw [D.interior_closure_domain (n + 1)]
    intro hf
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp
      (D.closure_domain_subset_closedBall n hzcl)) with hzlt | hzeq
    · exact hzout ((D.domain_preimage n).subset ⟨mem_ball_zero_iff.mpr hzlt, hf⟩)
    · have hn : ‖modelBlaschkeEval (D.parameter n) z‖ = 1 := by
        simpa only [modelBlaschke_eval] using (modelBlaschke (D.parameter n) haa).norm_eval_sphere hzeq
      have hlt := mem_ball_zero_iff.mp (D.domain_subset_disc (n + 1) hf)
      linarith

end MCWDClassification.ModelInfiniteHoleData
