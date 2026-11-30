module
public import MCWDClassification.DeckPerfectDescent
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Preimages of translation leaves under a nonconstant holomorphic map
have no isolated points, even at singular points of the induced foliation. -/
theorem translation_orbit_preimage_preperfect
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (G : unitDisc → unitDisc) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hn : ¬ ∃ c : unitDisc, ∀ x, G x = c) (a : unitDisc) :
    Preperfect (G ⁻¹' {b | ∃ e : H, e.val.val a = b}) := by
  obtain ⟨φ, hφ, hinj, _, htrans, hfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  have heq : G ⁻¹' {b | ∃ e : H, e.val.val a = b} =
      {x | (φ (G x)).im = (φ a).im} := by
    ext x
    exact (imaginary_eq_iff_translation_orbit H φ hinj htrans hfull a (G x)).symm.trans eq_comm
  rw [heq]
  exact disc_holomorphic_im_level_preperfect (φ ∘ G) (hφ.comp hG)
    (coordinate_comp_nonconstant φ hinj G hn) _

end MCWDClassification
