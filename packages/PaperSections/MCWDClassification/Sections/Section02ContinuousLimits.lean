module
public import MCWDClassification.DirectGeometricLimitCommutation
public import MCWDClassification.FuchsianTranslationReduction

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                    
                                                                     
                                          -/
theorem theorem_2_9 (H : ℕ → ClosedSubgroup DiscAut) (Γ : ClosedSubgroup DiscAut)
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (hlim : EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut)) (Γ : Set DiscAut))
    (γ : ∀ n, H n) (hγ : ∀ n, γ n ≠ 1)
    (hconv : Tendsto (fun n => (γ n : DiscAut)) atTop (𝓝 1)) :
    ConformallyConjugateToTranslations Γ translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧
        ConformallyConjugateToTranslations Γ (translationStrip height) := by
  apply fuchsian_geometric_limit_translation_classification_of_commute H Γ hH hlim γ hγ hconv
  intro e f
  exact geometric_limit_commute_of_small_elements H (Γ : Set DiscAut) hH hlim γ hγ hconv
    e.val f.val e.property f.property

end MCWDClassification
