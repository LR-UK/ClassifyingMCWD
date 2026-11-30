module
public import MCWDClassification.NetworkSourceTargetCells

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- A literal network-complement source piece is exactly the marked
component of the ORIGINAL ambient source over its actual target cell.
The forward target-cell assignment is derived from continuity; the reverse
containment uses the same original ambient connected component. -/
theorem source_network_piece_eq_target_cell_component
    {f : ℂ → ℂ} {X C Ω A : Set ℂ} {a x : ℂ}
    (hC : C = connectedComponentIn X a) (hf : ContinuousOn f C)
    (hm : MapsTo f C Ω) (hx : x ∈ C \ (closure C ∩ f ⁻¹' A)) :
    connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x =
      connectedComponentIn (X ∩ f ⁻¹' connectedComponentIn (Ω \ A) (f x)) x := by
  let K := closure C ∩ f ⁻¹' A
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ A) (f x)
  let Y := X ∩ f ⁻¹' Δ
  let E := connectedComponentIn Y x
  have hxD : x ∈ D := mem_connectedComponentIn hx
  have hDC : D ⊆ C := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hCX : C ⊆ X := hC ▸ connectedComponentIn_subset X a
  have him : f '' D ⊆ Δ := source_network_piece_image_subset_target_cell hf hm hx
  have hDY : D ⊆ Y := fun p hp => ⟨hCX (hDC hp),him (mem_image_of_mem f hp)⟩
  have hDE : D ⊆ E := isPreconnected_connectedComponentIn.subset_connectedComponentIn hxD hDY
  have hxY : x ∈ Y := hDY hxD
  have hEX : E ⊆ connectedComponentIn X x := connectedComponentIn_mono x inter_subset_left
  have hsame : connectedComponentIn X x = C :=
    (connectedComponentIn_eq (show x ∈ connectedComponentIn X a from hC ▸ hx.1)).symm.trans hC.symm
  have hEC : E ⊆ C := hEX.trans hsame.subset
  have hEcut : E ⊆ C \ K := by
    intro p hp
    have hpΔ : f p ∈ Δ := (connectedComponentIn_subset Y x hp).2
    exact ⟨hEC hp,fun hpK => (connectedComponentIn_subset (Ω \ A) (f x) hpΔ).2 hpK.2⟩
  exact hDE.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxY) hEcut)

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME actual source network piece is the radial-cut preimage
component for its actual target cell, at the SAME radius and marked point.
All continuity/target-cell data are derived from the actual meromorphic
map. This identity permits reuse of the existing cell radial-frontier APIs. -/
theorem forwardComponent_radial_network_piece_eq_cell_radial_component
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) (A : Set ℂ) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∀ x ∈ C \ K,
      let Δ := connectedComponentIn (Ω \ A) (f.representative x)
      connectedComponentIn (C \ K) x =
        connectedComponentIn ((U ∩ f.representative ⁻¹' Δ) ∩ ball (0 : ℂ) R) x := by
  dsimp only
  intro x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let X := (U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R
  let C := connectedComponentIn X a
  let K := closure C ∩ f.representative ⁻¹' A
  let Δ := connectedComponentIn (Ω \ A) (f.representative x)
  obtain ⟨_hK,hreg,_hfinite⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hgeneric := MCWDClassification.source_network_piece_eq_target_cell_component
    (C := C) rfl ((f.analyticOnNhd_regularSet.mono hreg).continuousOn.mono subset_closure)
    (fun p hp => (connectedComponentIn_subset X a hp).1.2) hx
  have hYeq : X ∩ f.representative ⁻¹' Δ = (U ∩ f.representative ⁻¹' Δ) ∩ ball (0 : ℂ) R := by
    ext p
    constructor
    · rintro ⟨⟨⟨hpU,_hpΩ⟩,hpBall⟩,hpΔ⟩
      exact ⟨⟨hpU,hpΔ⟩,hpBall⟩
    · rintro ⟨⟨hpU,hpΔ⟩,hpBall⟩
      exact ⟨⟨⟨hpU,(connectedComponentIn_subset (Ω \ A) (f.representative x) hpΔ).1⟩,hpBall⟩,hpΔ⟩
  change connectedComponentIn (C \ K) x = connectedComponentIn (X ∩ f.representative ⁻¹' Δ) x at hgeneric
  rw [hYeq] at hgeneric
  exact hgeneric

end WanderingDynamics.PlaneMeromorphicMap
