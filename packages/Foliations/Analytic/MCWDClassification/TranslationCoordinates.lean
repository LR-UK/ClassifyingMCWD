module
public import MCWDClassification.TranslationModels

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The two coordinate functions in a conformal conjugacy give an actual
homeomorphism of the open domains, with their existing subspace topologies. -/
def translationCoordinateHomeomorph (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z) : unitDisc ≃ₜ Ω where
  toFun z := ⟨φ z, hmφ z.property⟩
  invFun z := ⟨ψ z, hmψ z.property⟩
  left_inv z := Subtype.ext (hl z z.property)
  right_inv z := Subtype.ext (hr z z.property)
  continuous_toFun := (hφ.comp_continuous continuous_subtype_val (fun z => z.property)).subtype_mk _
  continuous_invFun := (hψ.comp_continuous continuous_subtype_val (fun z => z.property)).subtype_mk _

/-- A conformal translation conjugacy has an actual coordinate homeomorphism
intertwining every group element with a real translation. This exposes the
geometric coordinate change for the subsequent quotient-space arguments. -/
theorem exists_translationCoordinateHomeomorph (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (h : ConformallyConjugateToTranslations H Ω) :
    ∃ E : unitDisc ≃ₜ Ω,
      (∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
        (E (γ.val z) : ℂ) = (E z : ℂ) + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ ∈ H, ∀ z : unitDisc,
        (E (γ.val z) : ℂ) = (E z : ℂ) + (t : ℂ)) := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, ht, hfull⟩ := h
  exact ⟨translationCoordinateHomeomorph Ω φ ψ hφ.continuousOn hψ.continuousOn hmφ hmψ hl hr,
    ht, hfull⟩

end MCWDClassification
