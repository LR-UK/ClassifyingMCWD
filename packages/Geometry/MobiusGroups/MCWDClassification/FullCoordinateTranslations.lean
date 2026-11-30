module
public import MCWDClassification.CoordinateTranslationAutomorphisms
public import MCWDClassification.TranslationTopology
public import MCWDClassification.AmbientTranslationSubgroups

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- All disc automorphisms which are translations in a given coordinate. -/
def coordinateTranslationSubgroup (φ : ℂ → ℂ) : Subgroup DiscAut where
  carrier := {g | ∃ t : ℝ, ∀ z : unitDisc, φ (g.val z : ℂ) = φ (z : ℂ) + (t : ℂ)}
  one_mem' := ⟨0, by intro z; simp⟩
  mul_mem' := by
    rintro e f ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    intro z
    change φ (e.val (f.val z) : ℂ) = _
    rw [hs, ht]
    push_cast
    ring
  inv_mem' := by
    rintro e ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    intro z
    change φ (e.val.symm z : ℂ) = φ (z : ℂ) + ((-t : ℝ) : ℂ)
    simpa only [Complex.ofReal_neg, sub_eq_add_neg] using translation_inverse_formula φ e t ht z

/-- The parameter is recovered at zero, making the translation equations closed. -/
theorem coordinateTranslationSubgroup_isClosed (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) :
    IsClosed (coordinateTranslationSubgroup φ : Set DiscAut) := by
  have heq : (coordinateTranslationSubgroup φ : Set DiscAut) =
      {g | ∀ z : unitDisc, φ (g.val z : ℂ) = φ (z : ℂ) + (translationParameter φ g : ℂ)} := by
    ext g
    constructor
    · exact translationParameter_spec φ g
    · intro h
      exact ⟨translationParameter φ g, h⟩
  rw [heq]
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro z
  exact isClosed_eq
    (hφ.comp_continuous (continuous_subtype_val.comp (continuous_discAut_eval z))
      (fun g => (g.val z).property))
    (continuous_const.add (Complex.continuous_ofReal.comp (continuous_translationParameter φ hφ)))

def coordinateTranslationClosedSubgroup (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) : ClosedSubgroup DiscAut :=
  ⟨coordinateTranslationSubgroup φ, coordinateTranslationSubgroup_isClosed φ hφ⟩

/-- The full ambient translation group exists in any analytic coordinates
whose image is invariant under real translations. -/
theorem coordinateTranslationClosedSubgroup_full (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hψ : AnalyticOnNhd ℂ ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ w ∈ Ω, φ (ψ w) = w)
    (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω) :
    ConformallyConjugateToTranslations (coordinateTranslationClosedSubgroup φ hφ.continuousOn) Ω := by
  refine ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, ?_, ?_⟩
  · intro g hg
    exact hg
  · intro t
    let g := coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht t
    have hg : ∀ z : unitDisc, φ (g.val z : ℂ) = φ (z : ℂ) + (t : ℂ) :=
      coordinateTranslationAut_coordinate Ω φ ψ hφ hψ hmφ hmψ hl hr ht t
    exact ⟨g, ⟨t, hg⟩, hg⟩

/-- Closedness and nondiscreteness upgrade coordinate containment to fullness. -/
theorem full_translations_of_coordinates (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (h : HasConformalTranslationCoordinates H.toSubgroup Ω)
    (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω)
    (hn : ¬ DiscreteTopology H) : ConformallyConjugateToTranslations H Ω := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, hg⟩ := h
  apply conjugateToTranslations_of_closed_nondiscrete_subgroup
    (coordinateTranslationClosedSubgroup φ hφ.continuousOn) H Ω
    (coordinateTranslationClosedSubgroup_full Ω φ ψ hφ hψ hmφ hmψ hl hr ht) _ hn
  intro g hmem
  exact hg ⟨g, hmem⟩

end MCWDClassification

