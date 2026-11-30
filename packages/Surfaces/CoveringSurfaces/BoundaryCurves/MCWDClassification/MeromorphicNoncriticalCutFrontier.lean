module
public import MCWDClassification.MeromorphicPolygonalCriticalRadii

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Avoiding critical-point norms on the actual cutting circle, together
with the ALREADY specified critical-value avoidance on the target frontier,
makes the ENTIRE actual radial cut frontier noncritical. Actual compact
preimage closure and relative-frontier support supply the two cases. -/
theorem forwardComponent_radial_cut_frontier_noncritical
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) (R : ℝ)
    (hcircle : ∀ p ∈ (f.forwardComponent z n : Set ℂ), ‖p‖ = R →
      deriv f.representative p ≠ 0) :
    ∀ p ∈ frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a),
      deriv f.representative p ≠ 0 := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclW := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  have hFW := f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV
  intro p hp
  have hpclW : p ∈ closure W := closure_mono hCW (frontier_subset_closure hp)
  have hpU : p ∈ U := (hclW ▸ hpclW).1
  by_cases hpW : p ∈ W
  · apply hcircle p hpU
    have hps := f.forwardComponent_target_radial_cut_relative_frontier hz n hΩ a R ⟨hp, hpW⟩
    simpa only [mem_sphere, dist_zero_right] using hps
  · have hpFW : p ∈ frontier W := by
      rw [hW.frontier_eq]
      exact ⟨hpclW, hpW⟩
    have hptarget : f.representative p ∈ frontier Ω := (hFW ▸ hpFW).2
    intro hcrit
    exact Set.disjoint_left.mp havoid hptarget ⟨p, ⟨hpU, hcrit⟩, rfl⟩

end WanderingDynamics.PlaneMeromorphicMap
