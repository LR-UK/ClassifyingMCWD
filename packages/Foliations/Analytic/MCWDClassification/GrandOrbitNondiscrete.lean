module
public import MCWDClassification.TranslationOrbitPerfect
public import MCWDClassification.GrandOrbitClosureConstruction
public import MCWDClassification.Sections.Section04Homomorphisms

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The nondiscreteness conclusion of Proposition 4.8: the established
closure formula gives a perfect closure, and the grand orbit is nonempty. -/
theorem grandOrbit_not_isDiscrete_of_essentiallyThin
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (w : F.U 0) : ¬ IsDiscrete (F.grandOrbit w) := by
  obtain ⟨G, H, hG, hg, hcl, hd⟩ := L.exists_grandOrbit_closure_model hF
  have hn : ¬ DiscreteTopology H := fun hh => (hd.mp hh) hthin
  have hm := commuting_nondiscrete_free_group_translation_classification H
    (fun e he a => L.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a)
    (L.limit_commute_of_essentiallyThin hF hthin H hg) hn
  have hmodel : ∃ Ω : Set ℂ, ConformallyConjugateToTranslations H Ω := by
    rcases hm with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, hh⟩
    · exact ⟨translationStrip height, hh⟩
  obtain ⟨Ω, hΩ⟩ := hmodel
  obtain ⟨a, rfl⟩ := (L.cover 0).surjective w
  apply not_isDiscrete_of_perfect_closure _ ?_ ⟨isClosed_closure, ?_⟩
  · refine ⟨(L.cover 0).projection a, ?_⟩
    exact ⟨0, rfl⟩
  · rw [hcl a]
    exact preperfect_discCover_image (L.cover 0) _
      (translation_orbit_preimage_preperfect H Ω hΩ (G 0) (hG 0).1
        (hG 0).2.2.1 (G 0 a))

end MCWDClassification.PreferredDiscLift
