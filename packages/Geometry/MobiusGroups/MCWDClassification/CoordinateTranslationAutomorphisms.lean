module
public import MCWDClassification.CommutingTranslationCoordinates

@[expose] public section
open Set Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

section
variable (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
  (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hψ : AnalyticOnNhd ℂ ψ Ω)
  (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
  (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
  (hr : ∀ w ∈ Ω, φ (ψ w) = w)
  (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω)

/-- Pull back a real translation through the actual inverse coordinates. -/
def coordinateDiscTranslation (t : ℝ) (z : unitDisc) : unitDisc :=
  ⟨ψ (φ z + (t : ℂ)), hmψ (ht t _ (hmφ z.property))⟩

include hφ hψ in
theorem coordinateDiscTranslation_holomorphic (t : ℝ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (coordinateDiscTranslation Ω φ ψ hmφ hmψ ht t) := by
  apply (mdifferentiable_subtypeVal_comp_iff unitDisc _).mp
  intro z
  have ha : AnalyticAt ℂ (fun w => ψ (φ w + (t : ℂ))) (z : ℂ) :=
    (hψ _ (ht t _ (hmφ z.property))).comp (f := fun w : ℂ => φ w + (t : ℂ))
      ((hφ z z.property).add analyticAt_const)
  exact ha.differentiableAt.mdifferentiableAt.comp z (mdifferentiable_subtype_val unitDisc z)

include hr in
theorem coordinateDiscTranslation_coordinate (t : ℝ) (z : unitDisc) :
    φ (coordinateDiscTranslation Ω φ ψ hmφ hmψ ht t z : ℂ) = φ z + (t : ℂ) :=
  hr _ (ht t _ (hmφ z.property))

include hl hr in
theorem coordinateDiscTranslation_neg_cancel (t : ℝ) (z : unitDisc) :
    coordinateDiscTranslation Ω φ ψ hmφ hmψ ht (-t)
      (coordinateDiscTranslation Ω φ ψ hmφ hmψ ht t z) = z := by
  apply Subtype.ext
  change ψ (φ (coordinateDiscTranslation Ω φ ψ hmφ hmψ ht t z : ℂ) + ((-t : ℝ) : ℂ)) = z
  rw [coordinateDiscTranslation_coordinate Ω φ ψ hmφ hmψ hr ht]
  simpa using hl z z.property

/-- Every real translation in these coordinates is an actual holomorphic disc automorphism. -/
def coordinateTranslationAut (t : ℝ) : DiscAut := by
  let g := coordinateDiscTranslation Ω φ ψ hmφ hmψ ht
  have hg := coordinateDiscTranslation_holomorphic Ω φ ψ hφ hψ hmφ hmψ ht
  let E : unitDisc ≃ₜ unitDisc :=
    { toFun := g t
      invFun := g (-t)
      left_inv := coordinateDiscTranslation_neg_cancel Ω φ ψ hmφ hmψ hl hr ht t
      right_inv := by
        intro z
        simpa using coordinateDiscTranslation_neg_cancel Ω φ ψ hmφ hmψ hl hr ht (-t) z
      continuous_toFun := (hg t).continuous
      continuous_invFun := (hg (-t)).continuous }
  exact ⟨E, hg t, hg (-t)⟩

theorem coordinateTranslationAut_coordinate (t : ℝ) (z : unitDisc) :
    φ ((coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht t).val z : ℂ) =
      φ z + (t : ℂ) :=
  coordinateDiscTranslation_coordinate Ω φ ψ hmφ hmψ hr ht t z

end
end MCWDClassification

