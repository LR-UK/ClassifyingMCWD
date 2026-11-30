module
public import MCWDClassification.HolomorphicLevelInterior
public import MCWDClassification.TranslationOrbitDistanceLimits
public import MCWDClassification.GrandOrbitDiscreteDescent

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A translation-group orbit pulls back to a horizontal level of the
nonconstant holomorphic potential, so its preimage has empty interior. -/
theorem translation_orbit_preimage_interior_empty
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (G : unitDisc → unitDisc) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hn : ¬ ∃ c : unitDisc, ∀ x, G x = c) (a : unitDisc) :
    interior (G ⁻¹' {b | ∃ e : H, e.val.val a = b}) = ∅ := by
  obtain ⟨φ, hφ, hinj, _, htrans, hfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  have heq : G ⁻¹' {b | ∃ e : H, e.val.val a = b} =
      {x | (φ (G x)).im = (φ a).im} := by
    ext x
    exact (imaginary_eq_iff_translation_orbit H φ hinj htrans hfull a (G x)).symm.trans eq_comm
  rw [heq]
  exact disc_holomorphic_im_level_interior_empty (φ ∘ G) (hφ.comp hG)
    (coordinate_comp_nonconstant φ hinj G hn) _

/-- The nowhere-density descent at manuscript lines 989--990, using the
translation foliation and invariance under the covering's deck group. -/
theorem projected_translation_orbit_nowhere_dense
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (G : unitDisc → unitDisc) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hn : ¬ ∃ c : unitDisc, ∀ x, G x = c)
    (Ψ : discDeckGroup p →* H)
    (hΨ : ∀ γ u, G (γ.val.val u) = (Ψ γ).val.val (G u)) (a : unitDisc) :
    interior (closure (p.projection '' (G ⁻¹' {b | ∃ e : H, e.val.val a = b}))) = ∅ := by
  apply interior_closure_image_eq_empty_of_deckInvariant p _
    (limit_orbit_preimage_deckInvariant p G H Ψ hΨ a)
  rw [((translation_model_orbit_isClosed H Ω hconj a).preimage hG.continuous).closure_eq]
  exact translation_orbit_preimage_interior_empty H Ω hconj G hG hn a

end MCWDClassification
