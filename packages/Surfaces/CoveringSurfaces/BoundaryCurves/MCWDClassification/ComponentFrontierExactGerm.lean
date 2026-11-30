module
public import MCWDClassification.TopologicalAxisCoordinateGerms
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace MCWDClassification
/-- Retain the physical frontier germ from the existing component-chart proof,
rather than keeping only the newly restricted axis chart. -/
theorem frontier_connectedComponentIn_eventually_eq_of_axis
    {F : Set ℂ} (hF : IsOpen F) (a : ℂ) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn F a))
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : p ∈ e.source) (hzero : e p = 0)
    (haxis : ∀ w ∈ e.source, w ∈ frontier F ↔ (e w).re = 0) :
    ∀ᶠ w in 𝓝 p, w ∈ frontier (connectedComponentIn F a) ↔ w ∈ frontier F := by
  have hnon : (connectedComponentIn F a).Nonempty := by
    by_contra hn
    have he : connectedComponentIn F a = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [he] at hp
  have ha := connectedComponentIn_nonempty_iff.mp hnon
  have heq := connectedComponentIn_open_eq_compl_frontier hF ha
  have hsub : frontier (connectedComponentIn F a) ⊆ frontier F := by
    rw [heq]
    exact frontier_component_compl_subset isClosed_frontier a
  obtain ⟨P⟩ := nonempty_twoSidedCurvePlaque_of_axis_coordinate e hpe hzero haxis
  have hpD : p ∈ frontier (connectedComponentIn (frontier F)ᶜ a) := heq ▸ hp
  have hprop := P.frontier_propagates isClosed_frontier hpD
  rw [← heq] at hprop
  filter_upwards [P.neighborhood_open.mem_nhds P.mem_neighborhood] with w hw
  exact ⟨fun h => hsub h, fun h => hprop ⟨h, hw⟩⟩
end MCWDClassification
