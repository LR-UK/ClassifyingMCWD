module
public import MCWDClassification.HarmonicSequenceLevels
public import MCWDClassification.CoverHarmonicUniqueness

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Nonconstant holomorphic limit maps force nonconstant descended levels.
This uses the exact orbit/level correspondence and the translation coordinate,
so the coordinate witness need not be added to the sequence's interface. -/
theorem nonconstant_of_translation_orbit_levels
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (G : unitDisc → unitDisc) (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hGn : ¬ ∃ a : unitDisc, ∀ x, G x = a) (u : M → ℝ)
    (hlevels : ∀ a b : unitDisc, u (p.projection a) = u (p.projection b) ↔
      ∃ γ : H, γ.val.val (G a) = G b) :
    ∃ x y : M, u x ≠ u y := by
  obtain ⟨φ, hφhol, hφinj, _, hφtrans, hφfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  have hn := coordinate_comp_nonconstant φ hφinj G hGn
  by_contra hfalse
  push Not at hfalse
  apply hn
  apply disc_holomorphic_constant_of_im_constant (φ ∘ G) (hφhol.comp hGhol)
    (φ (G discZero)).im
  intro x
  exact (imaginary_eq_iff_translation_orbit H φ hφinj hφtrans hφfull
    (G x) (G discZero)).mpr ((hlevels x discZero).mp (hfalse _ _))

/-- The harmonic sequence, including nonconstancy and forward affine
uniqueness, from the preceding limit-function and limit-group data. The
foliation interface and range normalisation are not asserted here. -/
theorem exists_harmonic_sequence_with_level_uniqueness
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height))
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hGn : ∀ n, ¬ ∃ a : unitDisc, ∀ x, G n x = a)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (L.map n x)) :
    ∃ u : ∀ n, C(F.U n, ℝ), ∀ n,
      RiemannDynamics.MHarmonicOn (u n) univ ∧
      (∀ y, 0 < u n y) ∧
      (∀ y, u n y = u (n + 1) (F.map n y)) ∧
      (∀ a b : unitDisc, u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
        ∃ γ : H, γ.val.val (G n a) = G n b) ∧
      (∃ x y : F.U n, u n x ≠ u n y) ∧
      ∀ v : F.U n → ℝ, RiemannDynamics.MHarmonicOn v univ →
        (∀ x y, u n x = u n y → v x = v y) →
        ∃ a b : ℝ, ∀ y, v y = a * u n y + b := by
  obtain ⟨u, hu⟩ := exists_harmonic_sequence_with_orbit_levels F z L H hmodels G hGhol Ψ hG hrec
  obtain ⟨Ω, hconj⟩ : ∃ Ω : Set ℂ, ConformallyConjugateToTranslations H Ω := by
    rcases hmodels with h | ⟨height, _, h⟩
    · exact ⟨translationHalfPlane, h⟩
    · exact ⟨translationStrip height, h⟩
  refine ⟨u, fun n => ?_⟩
  obtain ⟨hh, hp, hr, hl⟩ := hu n
  have hn := nonconstant_of_translation_orbit_levels (L.cover n) H Ω hconj
    (G n) (hGhol n) (hGn n) (u n) hl
  refine ⟨hh, hp, hr, hl, hn, ?_⟩
  intro v hv hlevels
  exact affine_relation_of_surface_harmonic_levels (L.cover n) (u n) v hh hv hn hlevels

end MCWDClassification
