module
public import MCWDClassification.HolomorphicBandCoordinate
public import MCWDClassification.OpenStripAnnulusCoordinate

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Vertical translation normalizes a horizontal band without changing
its height or its real deck-translation parameters. -/
def horizontalBandToStrip (l r : ℝ) : openHorizontalBand l r ≃ₜ openTranslationStrip (r - l) where
  toFun z := ⟨(z : ℂ) - ⟨0, l⟩, by
    change 0 < z.val.im - l ∧ z.val.im - l < r - l
    have hz := z.property
    change l < z.val.im ∧ z.val.im < r at hz
    constructor <;> linarith⟩
  invFun z := ⟨(z : ℂ) + ⟨0, l⟩, by
    change l < z.val.im + l ∧ z.val.im + l < r
    have hz := z.property
    change 0 < z.val.im ∧ z.val.im < r - l at hz
    constructor <;> linarith⟩
  left_inv z := Subtype.ext (sub_add_cancel _ _)
  right_inv z := Subtype.ext (add_sub_cancel_right _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The standard-strip normalization and its inverse are holomorphic. -/
theorem horizontalBandToStrip_holomorphic (l r : ℝ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (horizontalBandToStrip l r) ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (horizontalBandToStrip l r).symm := by
  have hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (horizontalBandToStrip l r) := by
    apply mdifferentiable_lift (mdifferentiable_subtype_val (openTranslationStrip (r - l)))
      (openTranslationStrip (r - l)).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (horizontalBandToStrip l r).continuous
    exact ((differentiable_id.sub (differentiable_const (⟨0, l⟩ : ℂ))).mdifferentiable).comp
      (mdifferentiable_subtype_val (openHorizontalBand l r))
  refine ⟨hh, ?_⟩
  apply mdifferentiable_lift hh (horizontalBandToStrip l r).isLocalHomeomorph
    (horizontalBandToStrip l r).symm.continuous
  have hid : (horizontalBandToStrip l r) ∘ (horizontalBandToStrip l r).symm =
      (id : openTranslationStrip (r - l) → openTranslationStrip (r - l)) :=
    funext (horizontalBandToStrip l r).apply_symm_apply
  rw [hid]
  exact mdifferentiable_id

/-- Compose the constructed coordinate with the explicit vertical translation. -/
theorem normalize_holomorphic_band_coordinate
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ)
    (E : A ≃ₜ openHorizontalBand l r) (hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E)
    (q : unitDisc → ℂ) (hq : ∀ x : A, (E x : ℂ) = q x) :
    ∃ F : A ≃ₜ openTranslationStrip (r - l),
      (∀ x : A, (F x : ℂ) = q x - ⟨0, l⟩) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
  refine ⟨E.trans (horizontalBandToStrip l r), ?_,
    (horizontalBandToStrip_holomorphic l r).1.comp hE⟩
  intro x
  change (E x : ℂ) - ⟨0, l⟩ = _
  rw [hq]

end MCWDClassification
