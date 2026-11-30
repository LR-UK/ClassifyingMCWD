module
public import MCWDClassification.MeromorphicOpenWeightedLayers
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- Within an open target, the boundary of a canonical weighted layer is
supported on the actual mapped source boundary. This is only a support
inclusion, not a regularity or layer-length decomposition assertion. -/
theorem weighted_layer_frontier_subset_mapped_boundary {f : ℂ → ℂ} {C Ω : Set ℂ}
    (hC : IsOpen C) (hK : IsCompact (closure C)) (hf : AnalyticOnNhd ℂ f (closure C))
    (hnc : ∀ z ∈ closure C,¬ ∀ᶠ w in 𝓝 z,f w = f z) (hΩ : IsOpen Ω) (m : ℕ) :
    frontier (Ω ∩ {y : ℂ | (m : ℕ∞) ≤ fibreMultiplicity f C y}) ∩ Ω ⊆ f '' frontier C := by
  intro y hy
  by_contra hyn
  let E := Ω ∩ {y : ℂ | (m : ℕ∞) ≤ fibreMultiplicity f C y}
  have hfront : y ∉ interior E ∧ y ∉ interior Eᶜ := by
    simpa only [frontier_eq_inter_compl_interior,mem_inter_iff,mem_compl_iff] using hy.1
  have hstable := fibreMultiplicity_eventually_eq_off_compact_boundary hC hK hf hnc y hyn
  by_cases hm : (m : ℕ∞) ≤ fibreMultiplicity f C y
  · have hEn : E ∈ 𝓝 y := by
      filter_upwards [hstable,hΩ.mem_nhds hy.2] with w hw hwΩ
      refine ⟨hwΩ,?_⟩
      change (m : ℕ∞) ≤ fibreMultiplicity f C w
      rw [hw]
      exact hm
    exact hfront.1 (mem_interior_iff_mem_nhds.mpr hEn)
  · have hEn : Eᶜ ∈ 𝓝 y := by
      filter_upwards [hstable] with w hw
      intro hwE
      have hwm : (m : ℕ∞) ≤ fibreMultiplicity f C w := hwE.2
      rw [hw] at hwm
      exact hm hwm
    exact hfront.2 (mem_interior_iff_mem_nhds.mpr hEn)
end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap
/-- On the SAME actual cut, within the target Omega the canonical weighted
sheet boundary is supported on the image of the exact relative cut frontier. -/
theorem forwardComponent_radial_weighted_layer_boundary_support
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (r : ℝ) (m : ℕ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) r) a
    frontier (Ω ∩ {y : ℂ | (m : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ∩ Ω ⊆
      f.representative '' (frontier C ∩ W) := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) r) a
  change frontier (Ω ∩ {y : ℂ | (m : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ∩ Ω ⊆
    f.representative '' (frontier C ∩ W)
  have hCo : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  obtain ⟨hK,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a r
  have hs := MCWDClassification.weighted_layer_frontier_subset_mapped_boundary hCo hK
    (f.analyticOnNhd_regularSet.mono hreg) (fun p _ => f.not_eventually_const hn p) hΩ m
  intro y hy
  obtain ⟨p,hp,hpy⟩ := hs hy
  have hpcl : p ∈ closure W := closure_mono
    ((connectedComponentIn_subset _ _).trans inter_subset_left) (frontier_subset_closure hp)
  have hpU : p ∈ (f.forwardComponent z n : Set ℂ) := by
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV] at hpcl
    exact hpcl.1
  have hpΩ : f.representative p ∈ Ω := by rw [hpy]; exact hy.2
  exact ⟨p,⟨hp,hpU,hpΩ⟩,hpy⟩
end WanderingDynamics.PlaneMeromorphicMap


