module
public import MCWDClassification.GeometricDistanceLimits
public import MCWDClassification.DiscOrbitDistance

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The geometric distance limit in the actual hyperbolic disc metric. -/
theorem tendsto_discInfDist_of_geometric_limit
    (S : ℕ → Set unitDisc) (T : Set unitDisc)
    (hS : ∀ n, IsClosed (S n)) (hne : ∀ n, (S n).Nonempty) (hT : T.Nonempty)
    (hgeo : GeometricallyConverges S T)
    (x : ℕ → unitDisc) (a : unitDisc) (hx : Tendsto x atTop (𝓝 a))
    (hanti : Antitone (fun n => discInfDist (x n) (S n))) :
    Tendsto (fun n => discInfDist (x n) (S n)) atTop (𝓝 (discInfDist a T)) := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  let : ProperSpace unitDisc := discMetricSpace_proper
  exact tendsto_infDist_of_geometric_limit_of_antitone S T hS hne hT hgeo x a hx hanti

/-- Once the geometric limit is a closed orbit, zero limiting distance is
exactly membership in that orbit. No contracting conclusion is assumed. -/
theorem tendsto_discInfDist_zero_iff_mem_geometric_limit
    (S : ℕ → Set unitDisc) (T : Set unitDisc)
    (hS : ∀ n, IsClosed (S n)) (hne : ∀ n, (S n).Nonempty)
    (hT : T.Nonempty) (hTc : IsClosed T) (hgeo : GeometricallyConverges S T)
    (x : ℕ → unitDisc) (a : unitDisc) (hx : Tendsto x atTop (𝓝 a))
    (hanti : Antitone (fun n => discInfDist (x n) (S n))) :
    Tendsto (fun n => discInfDist (x n) (S n)) atTop (𝓝 0) ↔ a ∈ T := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  have ht := tendsto_discInfDist_of_geometric_limit S T hS hne hT hgeo x a hx hanti
  constructor
  · intro hzero
    exact (hTc.mem_iff_infDist_zero hT).mpr (tendsto_nhds_unique ht hzero)
  · intro ha
    have hzero : discInfDist a T = 0 := infDist_zero_of_mem ha
    rwa [hzero] at ht

end MCWDClassification
