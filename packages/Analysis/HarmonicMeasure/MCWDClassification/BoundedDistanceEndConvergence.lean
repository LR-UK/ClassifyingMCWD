module
public import MCWDClassification.EndCurveLimits
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
open Set Metric Filter
open scoped Topology
namespace MCWDClassification.SurfaceEnd

/-- In a proper metric space with preconnected closed balls, a bounded
perturbation of a curve approaching an end approaches that same end. This
is the metric transfer used in the radial-to-nontangential step. -/
theorem TendsToEnd.of_eventually_bounded_distance
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (hballs : ∀ x : X, ∀ r : ℝ, IsPreconnected (closedBall x r))
    {γ η : ℝ → X} {e : SurfaceEnd X} (hγ : TendsToEnd γ e)
    (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ᶠ t in atTop, dist (γ t) (η t) ≤ R) : TendsToEnd η e := by
  intro K hK
  let c := γ 0
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall c
  let L := closedBall c (r + R)
  have hL : IsCompact L := isCompact_closedBall c (r + R)
  have hKL : K ⊆ L := hr.trans (closedBall_subset_closedBall (by linarith))
  filter_upwards [hγ L hL, hbound] with t ht hdist
  have hγK : γ t ∈ e.region K hK := e.nested K L hK hL hKL ht
  have hout : r + R < dist (γ t) c := by
    have hn := e.region_subset_compl L hL ht
    exact lt_of_not_ge hn
  have havoid : closedBall (γ t) R ⊆ Kᶜ := by
    intro y hy hyK
    have hyc : dist y c ≤ r := hr hyK
    have hgy : dist (γ t) y ≤ R := by
      simpa only [mem_closedBall, dist_comm] using hy
    have htri := dist_triangle (γ t) y c
    linarith
  have hsub : closedBall (γ t) R ⊆ connectedComponentIn Kᶜ (γ t) :=
    (hballs (γ t) R).subset_connectedComponentIn (mem_closedBall_self hR) havoid
  rw [e.region_eq_component K hK hγK]
  apply hsub
  simpa only [mem_closedBall, dist_comm] using hdist

end MCWDClassification.SurfaceEnd
