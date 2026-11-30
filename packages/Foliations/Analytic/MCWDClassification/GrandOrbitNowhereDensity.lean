module
public import MCWDClassification.TranslationOrbitNowhereDensity
public import MCWDClassification.GrandOrbitLimitRelation
public import MCWDClassification.Sections.Section04Homomorphisms

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The nowhere-density conclusion of Proposition 4.8 for essentially thin
noncontracting systems, via the translation foliation of the limit group. -/
theorem grandOrbit_nowhere_dense_of_essentiallyThin
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (w : F.U 0) : interior (closure (F.grandOrbit w)) = ∅ := by
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hr, hd, hz, hm, he⟩ :=
    lemma_4_3 F z L hF
  have hn : ¬ DiscreteTopology H := fun hh => (hd.mp hh) hthin
  have hmodel : ∃ Ω : Set ℂ, ConformallyConjugateToTranslations H Ω := by
    rcases hm hn with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, hh⟩
    · exact ⟨translationStrip height, hh⟩
  obtain ⟨Ω, hΩ⟩ := hmodel
  obtain ⟨a, rfl⟩ := (L.cover 0).surjective w
  have hsub : F.grandOrbit ((L.cover 0).projection a) ⊆
      (L.cover 0).projection '' ((G 0) ⁻¹' {v | ∃ e : H, e.val.val (G 0 a) = v}) := by
    intro w hw
    obtain ⟨b, rfl⟩ := (L.cover 0).surjective w
    obtain ⟨k, γ, hγ⟩ := L.grandOrbit_implies_limit_deck_relation G
      (fun k u => congrFun (hG k).2.2.2.2 u) H Ψ hΨ a b hw
    refine ⟨b, ⟨(Ψ k γ)⁻¹, ?_⟩, rfl⟩
    change (Ψ k γ).val.val.symm (G 0 a) = G 0 b
    rw [hγ, Homeomorph.symm_apply_apply]
  apply subset_antisymm _ (empty_subset _)
  calc
    interior (closure (F.grandOrbit ((L.cover 0).projection a))) ⊆
        interior (closure ((L.cover 0).projection '' ((G 0) ⁻¹'
          {v | ∃ e : H, e.val.val (G 0 a) = v}))) := interior_mono (closure_mono hsub)
    _ = ∅ := projected_translation_orbit_nowhere_dense (L.cover 0) H Ω hΩ
      (G 0) (hG 0).1 (hG 0).2.2.1 (Ψ 0) (hΨ 0) (G 0 a)

end MCWDClassification.PreferredDiscLift
