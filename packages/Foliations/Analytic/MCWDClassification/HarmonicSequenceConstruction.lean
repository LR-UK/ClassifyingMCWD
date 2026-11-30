module
public import MCWDClassification.HolomorphicTranslationCoordinates
public import MCWDClassification.CoverHarmonicDescent

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The positive harmonic-function sequence constructed in the proof of
Theorem 5.1, with only the preceding limit-group and limit-function data as
inputs. Each coordinate is obtained from the genuine translation conjugacy.
Foliation identification and affine uniqueness are separate obligations. -/
theorem exists_positive_harmonic_sequence_of_limit_data
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height))
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (L.map n x)) :
    ∃ u : ∀ n, C(F.U n, ℝ), ∀ n,
      RiemannDynamics.MHarmonicOn (u n) univ ∧
      (∀ y, 0 < u n y) ∧
      ∀ y, u n y = u (n + 1) (F.map n y) := by
  obtain ⟨Ω, hconj, hpos⟩ : ∃ Ω : Set ℂ,
      ConformallyConjugateToTranslations H Ω ∧ ∀ v ∈ Ω, 0 < v.im := by
    rcases hmodels with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, hh, fun _ hv => hv⟩
    · exact ⟨translationStrip height, hh, fun _ hv => hv.1⟩
  obtain ⟨φ, hφhol, hφmap, hφtrans⟩ := exists_holomorphic_translation_coordinate H Ω hconj
  let cG (n : ℕ) : C(unitDisc, unitDisc) := ⟨G n, (hGhol n).continuous⟩
  have hex (n : ℕ) : ∃ u : C(F.U n, ℝ),
      (∀ x, u ((L.cover n).projection x) = (φ (G n x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ :=
    exists_harmonic_translation_coordinate (L.cover n) H φ (cG n)
      hφhol (hGhol n) (Ψ n) (hG n) hφtrans
  choose u hu hh using hex
  refine ⟨u, fun n => ⟨hh n, ?_, ?_⟩⟩
  · exact positive_of_imaginary_coordinate_descent (L.cover n) φ (G n) (u n)
      (hu n) (fun x => hpos (φ x) (hφmap x))
  · exact descended_coordinate_recursion F z L φ G (fun n => u n) hu hrec n

end MCWDClassification
