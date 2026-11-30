module
public import MCWDClassification.HorizontalBandHomeomorph
public import MCWDClassification.HolomorphicLiftedRegionProjection

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Holomorphicity in both directions for the constructed band coordinate.
The inverse is obtained by holomorphic lifting through the homeomorphism. -/
theorem horizontal_band_coordinate_holomorphic_both_ways
    (q : unitDisc → ℂ) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ)
    (E : A ≃ₜ openHorizontalBand l r)
    (hE : ∀ x : A, (E x : ℂ) = q x) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E.symm := by
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E := by
    apply mdifferentiable_lift (mdifferentiable_subtype_val (openHorizontalBand l r))
      (openHorizontalBand l r).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph E.continuous
    have heq : (Subtype.val : openHorizontalBand l r → ℂ) ∘ E =
        q ∘ (Subtype.val : A → unitDisc) := funext hE
    rw [heq]
    exact hq.comp (mdifferentiable_subtype_val A)
  refine ⟨hhol, ?_⟩
  apply mdifferentiable_lift hhol E.isLocalHomeomorph E.symm.continuous
  have hid : E ∘ E.symm = (id : openHorizontalBand l r → openHorizontalBand l r) :=
    funext E.apply_symm_apply
  rw [hid]
  exact mdifferentiable_id

end MCWDClassification
