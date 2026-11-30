module
public import MCWDClassification.FullCoordinateTranslations
public import MCWDClassification.CyclicTranslationOrbits

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- The existing real translation parameter homomorphism gives the exact
integral-power formula in ANY fixed analytic coordinate. -/
theorem prop52_coordinate_translation_zpow
    (φ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (γ : DiscAut) (t : ℝ)
    (hshift : ∀ a : unitDisc, φ (γ.val a) = φ a+(t : ℂ))
    (k : ℤ) (a : unitDisc) :
    φ ((γ^k).val a) = φ a+((k • t : ℝ) : ℂ) := by
  let J := coordinateTranslationClosedSubgroup φ hφ
  have ht : ∀ g ∈ J, ∃ s : ℝ, ∀ a : unitDisc, φ (g.val a) = φ a+(s : ℂ) :=
    fun _ h => h
  let g : J := ⟨γ,⟨t,hshift⟩⟩
  have hp : translationParameter φ γ = t := by
    unfold translationParameter
    rw [hshift discZero]
    simp
  have hh := translationParameter_spec φ (g^k).val (ht _ (g^k).property) a
  rw [translationParameter_zpow J φ ht g k,hp] at hh
  exact hh
end MCWDClassification
