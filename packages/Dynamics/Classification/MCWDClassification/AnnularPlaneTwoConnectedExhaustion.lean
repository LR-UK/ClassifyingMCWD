module
public import MCWDClassification.AnnularPlaneCoordinateConnectivity
public import MCWDClassification.RoundAnnulusCompactExhaustion

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Transport the actual nested annular exhaustion through the given
ambient topological coordinate. Every stage has TWO actual sphere
components by its two Jordan boundaries. -/
theorem exists_annular_plane_two_connected_exhaustion
    (E : OpenPartialHomeomorph ℂ ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hs : E.source = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}) :
    ∃ Ω : ℕ → Set ℂ, Monotone Ω ∧ (⋃ n, Ω n) = E.target ∧
      ∀ n, IsOpen (Ω n) ∧ IsConnected (Ω n) ∧ sphereConnectivity (Ω n) = 2 := by
  obtain ⟨a,b,hbounds,hm,hunion⟩ := exists_round_annulus_compact_subannulus_exhaustion r hr hr1
  let Ω : ℕ → Set ℂ := fun n => E '' {w : ℂ | a n < ‖w‖ ∧ ‖w‖ < b n}
  have hS (n : ℕ) : {w : ℂ | a n ≤ ‖w‖ ∧ ‖w‖ ≤ b n} ⊆ E.source := by
    intro w hw
    rw [hs]
    exact ⟨(hbounds n).2.1.trans_le hw.1,hw.2.trans_lt (hbounds n).2.2.2⟩
  refine ⟨Ω,fun _ _ h => image_mono (hm h),?_,?_⟩
  · change (⋃ n, E '' {w : ℂ | a n < ‖w‖ ∧ ‖w‖ < b n}) = E.target
    rw [←image_iUnion,hunion,←hs,E.image_source_eq_target]
  · intro n
    obtain ⟨ho,hc,_,_,_,_,_,_⟩ := prop52_partial_coordinate_annulus_geometry E
      (hbounds n).1 (hbounds n).2.2.1 (hS n)
    exact ⟨ho,hc,sphereConnectivity_partial_coordinate_annulus E (a n) (b n)
      (hbounds n).1 (hbounds n).2.2.1 (hS n)⟩
end MCWDClassification
