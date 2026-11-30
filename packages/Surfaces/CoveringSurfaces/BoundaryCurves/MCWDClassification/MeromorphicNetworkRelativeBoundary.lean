module
public import MCWDClassification.NetworkSourceTargetCells
public import MCWDClassification.MeromorphicRadialCutExhaustion
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The relative boundary of each ACTUAL source piece over its ACTUAL
cut target cell is precisely its part of the ORIGINAL relative boundary,
with the lifted network removed. It lies on the SAME circle. In particular
no lifted cut bank is charged to the free boundary. -/
theorem forwardComponent_radial_network_piece_relative_frontier
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : Set ℂ) (hA : IsClosed A) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' A
    IsClosed K → ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ A) (f.representative x)
      (frontier D ∩ f.representative ⁻¹' Δ = (frontier D ∩ (frontier C ∩ W)) \ K) ∧
        frontier D ∩ f.representative ⁻¹' Δ ⊆ sphere (0 : ℂ) R := by
  dsimp only
  intro hK x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ A) (f.representative x)
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  obtain ⟨_hK,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclW := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  have hFU : frontier C ⊆ U := by
    intro p hp
    exact (hclW ▸ closure_mono hCW (frontier_subset_closure hp)).1
  have heq := MCWDClassification.source_network_piece_relative_frontier_eq hC hΩ hA
    (fun p hp => (f.analyticOnNhd_regularSet p (hreg hp)).continuousAt)
    (fun p hp => (hCW hp).2) hK hx
  have hfinal : frontier D ∩ f.representative ⁻¹' Δ = (frontier D ∩ (frontier C ∩ W)) \ K := by
    rw [heq]
    ext p
    constructor
    · rintro ⟨⟨hpD,hpF,hpK⟩,hpΩ⟩
      exact ⟨⟨hpD,⟨hpF,⟨hFU hpF,hpΩ⟩⟩⟩,hpK⟩
    · rintro ⟨⟨hpD,hpF,hpW⟩,hpK⟩
      exact ⟨⟨hpD,⟨hpF,hpK⟩⟩,hpW.2⟩
  refine ⟨hfinal,?_⟩
  rw [hfinal]
  exact fun p hp => f.forwardComponent_target_radial_cut_relative_frontier hz n hΩ a R hp.1.2
end WanderingDynamics.PlaneMeromorphicMap
