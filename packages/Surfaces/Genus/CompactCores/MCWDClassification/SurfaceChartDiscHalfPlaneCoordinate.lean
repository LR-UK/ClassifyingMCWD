module
public import MCWDClassification.RoundDiscHalfPlaneCoordinate
public import MCWDClassification.ProperSurfaceRegularChartDiscs

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual chart-disc boundary has a holomorphic half-plane coordinate
on the ambient surface, retaining the open disc and its closed-disc image.
The statement does not assume that the surface is planar. -/
theorem exists_surface_chart_disc_halfplane_coordinate
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    (a p : N) (r : ℝ) (hr : 0 < r)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (hp : p ∈ (chartAt ℂ a).symm '' sphere (chartAt ℂ a a) r) :
    ∃ q : OpenPartialHomeomorph N ℂ,
      p ∈ q.source ∧ q.source ⊆ (chartAt ℂ a).source ∧ q p = 0 ∧
      ∀ z ∈ q.source,
        (z ∈ (chartAt ℂ a).symm '' ball (chartAt ℂ a a) r ↔ 0 < (q z).re) ∧
        (z ∈ (chartAt ℂ a).symm '' closedBall (chartAt ℂ a a) r ↔ 0 ≤ (q z).re) ∧
        (z ∈ (chartAt ℂ a).symm '' sphere (chartAt ℂ a a) r ↔ (q z).re = 0) := by
  let c := chartAt ℂ a
  have hpt : p ∈ c.source := by
    obtain ⟨w, hw, rfl⟩ := hp
    exact c.map_target (ht (sphere_subset_closedBall hw))
  have hcp : c p ∈ sphere (c a) r := by
    obtain ⟨w, hw, he⟩ := hp
    rw [← he, c.right_inv (ht (sphere_subset_closedBall hw))]
    exact hw
  obtain ⟨e, hpe, he0, _, _, heside⟩ :=
    exists_round_disc_halfplane_coordinate (c a) (c p) r hr hcp
  let q := c.trans e
  refine ⟨q, ⟨hpt, hpe⟩, fun _ hz => hz.1, he0, ?_⟩
  intro z hz
  have hball : z ∈ c.symm '' ball (c a) r ↔ c z ∈ ball (c a) r := by
    rw [c.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans ht)]
    exact and_iff_right hz.1
  have hclosed : z ∈ c.symm '' closedBall (c a) r ↔ c z ∈ closedBall (c a) r := by
    rw [c.symm_image_eq_source_inter_preimage ht]
    exact and_iff_right hz.1
  have hcircle : z ∈ c.symm '' sphere (c a) r ↔ c z ∈ sphere (c a) r := by
    rw [c.symm_image_eq_source_inter_preimage (sphere_subset_closedBall.trans ht)]
    exact and_iff_right hz.1
  exact ⟨hball.trans (heside (c z) hz.2).1,
    hclosed.trans (heside (c z) hz.2).2.1,
    hcircle.trans (heside (c z) hz.2).2.2⟩

#print axioms exists_surface_chart_disc_halfplane_coordinate
end MCWDClassification
