module
public import MCWDClassification.FullCoordinateTranslations

@[expose] public section
open Set Metric
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The fullness step with the original coordinate retained. This supplies
the full-action field needed when the foliation has already been constructed
using a specific boundary Cayley or strip coordinate. -/
theorem full_translation_action_in_given_coordinates
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hψ : AnalyticOnNhd ℂ ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ w ∈ Ω, φ (ψ w) = w)
    (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω)
    (hg : ∀ e : H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (e.val.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (hn : ¬ DiscreteTopology H) :
    ∀ t : ℝ, ∃ e : H, ∀ z : unitDisc,
      φ (e.val.val z : ℂ) = φ (z : ℂ) + (t : ℂ) := by
  let A := coordinateTranslationClosedSubgroup φ hφ.continuousOn
  have hA : ConformallyConjugateToTranslations A Ω :=
    coordinateTranslationClosedSubgroup_full Ω φ ψ hφ hψ hmφ hmψ hl hr ht
  have hle : H.toSubgroup ≤ A.toSubgroup := by
    intro e he
    exact hg ⟨e, he⟩
  have heq : H = A := closed_nondiscrete_subgroup_eq_of_le_translation_group A H Ω hA hle hn
  intro t
  let e := coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht t
  have he : ∀ z : unitDisc, φ (e.val z : ℂ) = φ (z : ℂ) + (t : ℂ) :=
    coordinateTranslationAut_coordinate Ω φ ψ hφ hψ hmφ hmψ hl hr ht t
  have hemem : e ∈ H.toSubgroup := by
    rw [heq]
    exact ⟨t, he⟩
  exact ⟨⟨e, hemem⟩, he⟩

end MCWDClassification
