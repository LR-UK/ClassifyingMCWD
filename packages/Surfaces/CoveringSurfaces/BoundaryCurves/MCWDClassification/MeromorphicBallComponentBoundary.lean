module
public import MCWDClassification.MeromorphicSpherePreimages
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Tactic

@[expose] public section
open Set Filter Topology Metric Function
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A finite frontier point of an actual bounded-disc preimage component
is a regular point of the meromorphic map, with value on the target circle.
Compactness of the closed target disc excludes a pole; no extension or
properness of the component restriction is assumed. -/
theorem ball_preimage_component_frontier_regular_circle
    (f : PlaneMeromorphicMap) {a b w : ℂ} {R : ℝ}
    (ha : a ∈ f.regularPreimage (ball b R))
    (hw : w ∈ frontier (connectedComponentIn (f.regularPreimage (ball b R)) a)) :
    AnalyticAt ℂ f.representative w ∧ ‖f.representative w - b‖ = R := by
  have hv := f.preimageComponent_frontier_sphereValue isOpen_ball ha hw
  have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall b R) :=
    (isCompact_closedBall b R |>.image OnePoint.continuous_coe).isClosed
  have hsub : (((↑) : ℂ → OnePoint ℂ) '' ball b R) ⊆
      (((↑) : ℂ → OnePoint ℂ) '' closedBall b R) :=
    image_mono ball_subset_closedBall
  obtain ⟨v, hvball, he⟩ := closure_minimal hsub hclosed hv.1
  have hwreg : AnalyticAt ℂ f.representative w := by
    by_contra hn
    rw [FunctionTheory.meromorphicSphereValue_of_not_analytic hn] at he
    exact OnePoint.coe_ne_infty v he
  rw [FunctionTheory.meromorphicSphereValue_of_analytic hwreg] at he
  have he' : v = f.representative w := OnePoint.coe_injective he
  have hnot : f.representative w ∉ ball b R := by
    intro hh
    apply hv.2
    rw [(OnePoint.isOpen_image_coe.mpr isOpen_ball).interior_eq,
      FunctionTheory.meromorphicSphereValue_of_analytic hwreg]
    exact ⟨_, hh, rfl⟩
  refine ⟨hwreg, le_antisymm ?_ ?_⟩
  · rw [← he']
    simpa only [mem_closedBall, dist_eq_norm] using hvball
  · exact le_of_not_gt (fun hh => hnot (by simpa only [mem_ball, dist_eq_norm] using hh))

end WanderingDynamics.PlaneMeromorphicMap
