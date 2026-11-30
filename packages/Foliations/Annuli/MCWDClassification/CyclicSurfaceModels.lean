module
public import MCWDClassification.PositiveTranslationPeriod
public import MCWDClassification.TranslationSurfaceModel
public import MCWDClassification.InfiniteCyclicDeckGroups

@[expose] public section
open Set Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The surface-model inference at source line 796: a nontrivial discrete
deck subgroup of one of the two translation limit groups gives a round
annulus model, allowing inner radius zero for the punctured-disc case.
Cyclicity, positive period and the coordinate map are proved, not assumed. -/
theorem surface_round_model_of_translation_limit
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (hnot : ¬ SimplyConnectedSpace M)
    (H : ClosedSubgroup DiscAut) (hKH : discDeckGroup p ≤ H.toSubgroup)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ Nonempty (M ≃ₜ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}) := by
  let : Nontrivial (discDeckGroup p) := discDeckGroup_nontrivial_of_not_simplyConnected p hnot
  rcases hmodels with hhalf | ⟨height, hh, hstrip⟩
  · let : IsCyclic (discDeckGroup p) :=
      discDeckGroup_isCyclic_of_le_translation_group p H translationHalfPlane hhalf hKH
    obtain ⟨E, t, ht, hperiod⟩ := exists_positive_cover_coordinate p H translationHalfPlane hhalf hKH
    exact ⟨0, le_rfl, zero_lt_one, surface_homeomorph_puncturedDisc p E t ht hperiod⟩
  · let : IsCyclic (discDeckGroup p) :=
      discDeckGroup_isCyclic_of_le_translation_group p H (translationStrip height) hstrip hKH
    obtain ⟨E, t, ht, hperiod⟩ := exists_positive_cover_coordinate p H (translationStrip height) hstrip hKH
    obtain ⟨r, hr0, hr1, Q⟩ := surface_homeomorph_roundAnnulus p height hh E t ht hperiod
    exact ⟨r, hr0.le, hr1, Q⟩

end MCWDClassification
