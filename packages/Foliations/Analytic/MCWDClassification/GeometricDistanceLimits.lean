module
public import MCWDClassification.GeometricLimits
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Identify a convergent sequence of distances to geometrically convergent
closed sets in a proper metric space. Approximating limit points gives the
upper bound; compactness of minimizing points gives the lower bound. This
is the metric limit argument used in Theorem 4.6, lines 862--875. -/
theorem infDist_eq_of_geometric_limit_and_distance_limit
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (S : ℕ → Set X) (T : Set X)
    (hS : ∀ n, IsClosed (S n)) (hne : ∀ n, (S n).Nonempty) (hT : T.Nonempty)
    (hgeo : GeometricallyConverges S T)
    (x : ℕ → X) (a : X) (hx : Tendsto x atTop (𝓝 a))
    (l : ℝ) (hd : Tendsto (fun n => infDist (x n) (S n)) atTop (𝓝 l)) :
    l = infDist a T := by
  apply le_antisymm
  · apply (le_infDist hT).mpr
    intro b hb
    obtain ⟨y, hy, hyt⟩ := hgeo.2 b hb
    exact le_of_tendsto_of_tendsto hd (hx.dist hyt)
      (Eventually.of_forall (fun n => infDist_le_dist_of_mem (hy n)))
  · choose y hy hmin using fun n => (hS n).exists_infDist_eq_dist (hne n) (x n)
    have hbound : Tendsto (fun n => dist a (x n) + infDist (x n) (S n)) atTop (𝓝 l) := by
      simpa using ((tendsto_const_nhds (x := a)).dist hx).add hd
    have hevent : ∀ᶠ n in atTop, y n ∈ closedBall a (l + 1) := by
      filter_upwards [(tendsto_order.mp hbound).2 (l + 1) (by linarith)] with n hn
      have htri := dist_triangle a (x n) (y n)
      rw [← hmin n] at htri
      rw [mem_closedBall, dist_comm]
      exact (htri.trans_lt hn).le
    obtain ⟨b, _, k, hk, hyt⟩ := (isCompact_closedBall a (l + 1)).tendsto_subseq' hevent.frequently
    have hb : b ∈ T := hgeo.1 k hk (y ∘ k) b (fun n => hy (k n)) hyt
    have hdist : Tendsto (fun n => infDist (x (k n)) (S (k n))) atTop (𝓝 (dist a b)) := by
      simpa only [hmin, comp_apply] using (hx.comp hk.tendsto_atTop).dist hyt
    have heq : l = dist a b := tendsto_nhds_unique (hd.comp hk.tendsto_atTop) hdist
    rw [heq]
    exact infDist_le_dist_of_mem hb

/-- In the monotone-distance setting of the manuscript, nonnegativity
supplies convergence and the geometric-limit argument identifies its value. -/
theorem tendsto_infDist_of_geometric_limit_of_antitone
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (S : ℕ → Set X) (T : Set X)
    (hS : ∀ n, IsClosed (S n)) (hne : ∀ n, (S n).Nonempty) (hT : T.Nonempty)
    (hgeo : GeometricallyConverges S T)
    (x : ℕ → X) (a : X) (hx : Tendsto x atTop (𝓝 a))
    (hanti : Antitone (fun n => infDist (x n) (S n))) :
    Tendsto (fun n => infDist (x n) (S n)) atTop (𝓝 (infDist a T)) := by
  have hb : BddBelow (range (fun n => infDist (x n) (S n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact infDist_nonneg⟩
  have ht := tendsto_atTop_ciInf hanti hb
  have heq := infDist_eq_of_geometric_limit_and_distance_limit S T hS hne hT hgeo
    x a hx _ ht
  rwa [heq] at ht

end MCWDClassification
