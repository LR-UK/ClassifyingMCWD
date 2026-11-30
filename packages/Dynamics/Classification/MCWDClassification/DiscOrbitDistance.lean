module
public import MCWDClassification.DiscMetric
public import MCWDClassification.DiscAutomorphismGroup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Distance to a set in the genuine hyperbolic disc metric, without
installing that metric as a competing global instance. -/
def discInfDist (a : unitDisc) (S : Set unitDisc) : ℝ :=
  @Metric.infDist unitDisc discMetricSpace.toPseudoMetricSpace a S

/-- Hyperbolic closed balls are compact in the original disc topology. -/
theorem discMetricSpace_proper :
    @ProperSpace unitDisc discMetricSpace.toPseudoMetricSpace := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  refine ⟨fun a r => ?_⟩
  change IsCompact {b : unitDisc | RiemannDynamics.hyperbolicDistDisk (b : ℂ) (a : ℂ) ≤ r}
  simpa only [RiemannDynamics.hyperbolicDistDisk_comm] using disc_sublevel_isCompact a r

/-- A covering distance equals the hyperbolic distance to the second
covering fibre, with the first lift fixed. -/
theorem coverDistance_eq_discInfDist_fibre
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (a : unitDisc) (y : M) :
    coverDistance p (p.projection a) y = discInfDist a {b | p.projection b = y} := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  change coverDistance p (p.projection a) y = infDist a {b | p.projection b = y}
  have hne : ({b | p.projection b = y} : Set unitDisc).Nonempty := p.surjective y
  apply le_antisymm
  · apply (le_infDist hne).mpr
    intro b hb
    change p.projection b = y at hb
    change coverDistance p (p.projection a) y ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)
    simpa only [hb] using coverDistance_le p a b
  · obtain ⟨b, hb, hd⟩ := exists_minimising_lift p a y
    rw [hd]
    exact infDist_le_dist_of_mem hb

/-- The orbit-distance expression used at manuscript lines 856--858:
the covering fibre is exactly the orbit of any chosen second lift. -/
theorem coverDistance_eq_discInfDist_deck_orbit
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (a b : unitDisc) :
    coverDistance p (p.projection a) (p.projection b) =
      discInfDist a (range (fun γ : discDeckGroup p => γ.val.val b)) := by
  rw [← discCover_fibre_eq_deck_range p b]
  exact coverDistance_eq_discInfDist_fibre p a (p.projection b)

end MCWDClassification
