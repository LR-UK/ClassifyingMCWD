module
public import MCWDClassification.FullCoordinateTranslations

@[expose] public section
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The classification step of Theorem 2.9 after commutativity, freeness and
nondiscreteness have been established: both conclusions are full conjugacies. -/
theorem commuting_nondiscrete_free_group_translation_classification
    (H : ClosedSubgroup DiscAut)
    (hf : ∀ e : H, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z)
    (hc : ∀ e f : H, Commute e.val f.val)
    (hn : ¬ DiscreteTopology H) :
    ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height) := by
  classical
  have hnontriv : ∃ e : H, e ≠ 1 := by
    by_contra h
    push Not at h
    have : Subsingleton H := ⟨fun e f => (h e).trans (h f).symm⟩
    exact hn inferInstance
  rcases commuting_free_group_translation_coordinates H hf hc hnontriv with h | h
  · left
    apply full_translations_of_coordinates H translationHalfPlane h _ hn
    intro t w hw
    simpa [translationHalfPlane] using hw
  · right
    refine ⟨Real.pi, Real.pi_pos, ?_⟩
    apply full_translations_of_coordinates H (translationStrip Real.pi) h _ hn
    intro t w hw
    simpa [translationStrip] using hw

end MCWDClassification
