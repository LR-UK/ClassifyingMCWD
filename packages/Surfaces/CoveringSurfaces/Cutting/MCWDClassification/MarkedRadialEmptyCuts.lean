module
public import MCWDClassification.MeromorphicPrincipalAreaBound
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification

/-- The SAME marked radial component is empty until the radius contains
its mark. Both the original squared area and original free-circle length
vanish exactly; no separate boundary-support convention is introduced. -/
theorem marked_radial_small_cut_area_length_eq_zero
    (W : Set ℂ) (δ : ℂ → ℝ) (ρ : ℂ → ℝ≥0∞) (a : ℂ) (R : ℝ) (hR : R ≤ ‖a‖) :
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    C = ∅ ∧ (∫ y in C,δ y^2) = 0 ∧
      TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R = 0 := by
  dsimp only
  have ha : a ∉ W ∩ ball (0 : ℂ) R := by
    intro h
    have hn : ‖a‖ < R := by simpa only [mem_ball,dist_zero_right] using h.2
    exact (not_lt_of_ge hR) hn
  have hC := connectedComponentIn_eq_empty ha
  refine ⟨hC,?_,?_⟩
  · rw [hC]
    simp
  · rw [hC]
    simp only [frontier_empty,empty_inter,indicator_empty]
    exact TauCeti.circleLIntegral_zero 0 R

/-- Extend the actual large-radius local estimate to the exact all-radius
input of the checked length-area consumer. Small cuts contribute zero
area AND zero original boundary term, so only a nonnegative constant is
needed there. No change to the original exceptional-radius set. -/
theorem marked_radial_principal_all_radii_of_large_radii
    (W : Set ℂ) (δ : ℂ → ℝ) (ρ : ℂ → ℝ≥0∞) (a : ℂ) (N : Set ℝ)
    (q C h : ℝ) (hC : 0 ≤ C) :
    let cuts := fun R : ℝ => connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let I := fun R => ∫ y in cuts R,δ y^2
    let L := fun R => TauCeti.circleLIntegral ((frontier (cuts R) ∩ W).indicator ρ) 0 R
    (∀ R,0 < R → R ∉ N → ‖a‖ < R → L R < ∞ → q*I R ≤ C+h*(L R).toReal) →
      ∀ R,0 < R → R ∉ N → L R < ∞ → q*I R ≤ C+h*(L R).toReal := by
  dsimp only
  intro hprincipal R hR hRN hL
  by_cases ha : ‖a‖ < R
  · exact hprincipal R hR hRN ha hL
  · obtain ⟨_hEmpty,hI,hLength⟩ := marked_radial_small_cut_area_length_eq_zero W δ ρ a R (le_of_not_gt ha)
    rw [hI,hLength,ENNReal.toReal_zero,mul_zero,mul_zero,add_zero]
    exact hC
end MCWDClassification
