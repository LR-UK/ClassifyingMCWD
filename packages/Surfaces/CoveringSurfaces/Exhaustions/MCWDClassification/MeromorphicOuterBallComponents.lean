module
public import MCWDClassification.InfinityClusterTailWitnesses
public import MCWDClassification.MeromorphicClusterCuttingCircle
public import MCWDClassification.MeromorphicBallComponentSourceContainment
public import MCWDClassification.MeromorphicBallComponentConullImage
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- An actual ball-preimage component cannot cross an avoided cutting
circle. Source containment and the connected intermediate-value argument
are derived for the SAME marked component. -/
theorem ball_preimage_component_outside_cutting_circle
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {a b : ℂ} {r R : ℝ}
    (hball : ball b r ⊆ (f.forwardComponent z (n+1) : Set ℂ))
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.regularPreimage (ball b r))
    (hfar : R < ‖a‖)
    (hcircle : ∀ x ∈ (f.forwardComponent z n : Set ℂ), ‖x‖ = R →
      f.representative x ∉ ball b r) :
    ∀ x ∈ connectedComponentIn (f.regularPreimage (ball b r)) a, R < ‖x‖ := by
  have hconn := (isConnected_connectedComponentIn_iff.mpr ha.2).2
  have haC := mem_connectedComponentIn ha.2
  have hCU := f.ball_preimage_component_subset_forwardComponent hn hz n hball ha.1
  intro x hx
  by_contra hle
  obtain ⟨w,hw,hwR⟩ := hconn.intermediate_value hx haC continuous_norm.continuousOn
    (show R ∈ Icc ‖x‖ ‖a‖ from ⟨le_of_not_gt hle,hfar.le⟩)
  exact hcircle w (hCU hw) hwR ((connectedComponentIn_subset _ _ hw).2)

/-- Actual nonproper Fatou maps supply marked target-disc components
arbitrarily far out in the source. Each component remains entirely beyond
the selected cutting circle and has conull target image. The radii depend
on the cutting circle: no open-cluster or infinite-valence conclusion is
silently inserted. -/
theorem nonproper_forwardComponent_outer_ball_components
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n)) :
    ∃ b ∈ (f.forwardComponent z (n+1) : Set ℂ), ∀ M : ℝ,
      ∃ R : ℝ, M < R ∧ 0 < R ∧ ∃ ε : ℝ, 0 < ε ∧
        ball b ε ⊆ (f.forwardComponent z (n+1) : Set ℂ) ∧
        ∀ r : ℝ, 0 < r → r < ε →
          ∃ a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.regularPreimage (ball b r),
            (∀ x ∈ connectedComponentIn (f.regularPreimage (ball b r)) a, R < ‖x‖) ∧
            (∀ᵐ y : ℂ ∂volume.restrict (ball b r),
              ∃ x ∈ connectedComponentIn (f.regularPreimage (ball b r)) a,
                f.representative x = y) := by
  obtain ⟨b,hb,htail⟩ := f.nonproper_forwardComponent_tail_witnesses hn hz n hnp
  obtain ⟨c,hc,δ,hδ,hout⟩ := f.fatou_exists_regular_outside_small_target_balls hn hz b
  refine ⟨b,hb,fun M => ?_⟩
  obtain ⟨R,hRM,hR,ε,hε,hεV,hcirc⟩ :=
    f.forwardComponent_exists_target_avoiding_cutting_circle hn hz n hb M
  refine ⟨R,hRM,hR,min ε δ,lt_min hε hδ,
    (ball_subset_ball (min_le_left ε δ)).trans hεV,fun r hr hrsmall => ?_⟩
  obtain ⟨a,ha,hafar,hfa⟩ := htail (closedBall (0 : ℂ) R) (isCompact_closedBall _ _) r hr
  have haReg : a ∈ f.regularSet := f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) ha) 0
  have haPre : a ∈ f.regularPreimage (ball b r) := ⟨haReg,hfa⟩
  have hrad : r < ε := lt_of_lt_of_le hrsmall (min_le_left ε δ)
  have hball := (ball_subset_ball hrad.le).trans hεV
  refine ⟨a,⟨ha,haPre⟩, ?_, ?_⟩
  · apply f.ball_preimage_component_outside_cutting_circle hn hz n hball ⟨ha,haPre⟩
    · simpa only [mem_closedBall,dist_zero_right,not_le] using hafar
    · intro x hx hxR hfx
      exact hcirc x hx hxR (ball_subset_ball hrad.le hfx)
  · exact f.ball_preimage_component_ae_target_has_preimage haPre hc
      (hout r (lt_of_lt_of_le hrsmall (min_le_right ε δ)))

end WanderingDynamics.PlaneMeromorphicMap
