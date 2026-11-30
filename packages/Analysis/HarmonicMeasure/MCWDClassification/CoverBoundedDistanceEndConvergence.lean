module
public import MCWDClassification.ConnectedHyperbolicBalls
public import MCWDClassification.BoundedDistanceEndConvergence

@[expose] public section
open Set Metric Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.SurfaceEnd

/-- Bounded hyperbolic distance preserves the end approached on an actual
surface with its universal-cover metric. -/
theorem TendsToEnd.of_bounded_cover_distance
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    {γ η : ℝ → M} {e : SurfaceEnd M} (hγ : TendsToEnd γ e)
    (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ᶠ t in atTop, coverDistance p (γ t) (η t) ≤ R) :
    TendsToEnd η e := by
  let := coverMetricSpace p
  let : ProperSpace M := coverMetricSpace_proper p
  have hballs : ∀ x : M, ∀ r : ℝ, IsPreconnected (closedBall x r) := by
    intro x r
    change IsPreconnected {y | coverDistance p y x ≤ r}
    simpa only [coverDistance_comm p] using coverClosedBall_isPreconnected p x r
  exact hγ.of_eventually_bounded_distance hballs R hR hbound

/-- The covering projection transfers a disc distance bound to a common
surface end, as required in the radial-to-nontangential argument. -/
theorem TendsToEnd.projection_of_bounded_disc_distance
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    {γ η : ℝ → unitDisc} {e : SurfaceEnd M}
    (hγ : TendsToEnd (fun t => p.projection (γ t)) e)
    (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ᶠ t in atTop,
      RiemannDynamics.hyperbolicDistDisk (γ t : ℂ) (η t : ℂ) ≤ R) :
    TendsToEnd (fun t => p.projection (η t)) e := by
  apply hγ.of_bounded_cover_distance p R hR
  filter_upwards [hbound] with t ht
  exact (coverDistance_le p (γ t) (η t)).trans ht

end MCWDClassification.SurfaceEnd
