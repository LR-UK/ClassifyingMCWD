module
public import MCWDClassification.CoordinateTranslationAutomorphisms
public import MCWDClassification.TranslationTopology
public import MCWDClassification.AffineConjugation

@[expose] public section
open Set Metric Filter Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- An injective coordinate determines a disc automorphism from its action. -/
theorem discAut_eq_of_coordinate (φ ψ : ℂ → ℂ)
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (e f : DiscAut)
    (h : ∀ z : unitDisc, φ (e.val z : ℂ) = φ (f.val z : ℂ)) : e = f := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  have he := congrArg ψ (h z)
  simpa only [hl _ (e.val z).property, hl _ (f.val z).property] using he

section
variable (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
  (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hψ : AnalyticOnNhd ℂ ψ Ω)
  (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
  (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
  (hr : ∀ w ∈ Ω, φ (ψ w) = w)
  (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω)

/-- The constructed translation group depends continuously on its real parameter. -/
theorem continuous_coordinateTranslationAut :
    Continuous (coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht) := by
  exact continuous_translationFamily φ ψ Ω hφ.continuousOn hψ.continuousOn hmφ hl
    (coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht) id continuous_id
    (coordinateTranslationAut_coordinate Ω φ ψ hφ hψ hmφ hmψ hl hr ht)

/-- Zero translation is the identity automorphism. -/
theorem coordinateTranslationAut_zero :
    coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht 0 = 1 := by
  apply discAut_eq_of_coordinate φ ψ hl
  intro z
  simpa using coordinateTranslationAut_coordinate Ω φ ψ hφ hψ hmφ hmψ hl hr ht 0 z

include hφ hψ hmφ hmψ hl hr ht in
/-- Vanishing translation parameters give convergence in the automorphism topology. -/
theorem tendsto_one_of_translation_parameters (g : ℕ → DiscAut) (t : ℕ → ℝ)
    (hg : ∀ n (z : unitDisc), φ ((g n).val z : ℂ) = φ (z : ℂ) + (t n : ℂ))
    (ht0 : Tendsto t atTop (𝓝 0)) : Tendsto g atTop (𝓝 1) := by
  have he (n : ℕ) : g n = coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht (t n) := by
    apply discAut_eq_of_coordinate φ ψ hl
    intro z
    exact (hg n z).trans (coordinateTranslationAut_coordinate Ω φ ψ hφ hψ hmφ hmψ hl hr ht (t n) z).symm
  have hc := (continuous_coordinateTranslationAut Ω φ ψ hφ hψ hmφ hmψ hl hr ht).tendsto 0
  rw [coordinateTranslationAut_zero Ω φ ψ hφ hψ hmφ hmψ hl hr ht] at hc
  exact (hc.comp ht0).congr (fun n => (he n).symm)

include hφ hψ hmφ hmψ hl hr ht in
/-- Shrinking affine conjugation parameters force the conjugates to the identity. -/
theorem tendsto_affine_conjugates (e d : DiscAut) (s b t : ℝ)
    (he : ∀ z : unitDisc, φ (e.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ))
    (hd : ∀ z : unitDisc, φ (d.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (hs : Tendsto (fun n : ℕ => s ^ n * t) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => e ^ n * d * (e ^ n)⁻¹) atTop (𝓝 1) := by
  exact tendsto_one_of_translation_parameters Ω φ ψ hφ hψ hmφ hmψ hl hr ht
    _ _ (fun n => affine_power_conjugate_translation φ e d s b t he hd n) hs

end
end MCWDClassification
