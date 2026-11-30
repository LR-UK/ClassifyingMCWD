module
public import MCWDClassification.TranslationOrbitLevels
public import MCWDClassification.CoverHarmonicDescent

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- The positive harmonic coordinate has exactly the pulled-back limit-group
orbits as its level sets. The full conjugacy is used to prove the reverse
inclusion. Connected leaves and singular-foliation structure remain separate. -/
theorem exists_positive_harmonic_coordinate_with_orbit_levels
    (p : DiscCover M) (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hpos : ∀ w ∈ Ω, 0 < w.im)
    (G : C(unitDisc, unitDisc)) (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x)) :
    ∃ u : C(M, ℝ), RiemannDynamics.MHarmonicOn u univ ∧
      (∀ y, 0 < u y) ∧ ∀ a b : unitDisc,
      (u (p.projection a) = u (p.projection b) ↔
        ∃ γ : H, γ.val.val (G a) = G b) := by
  obtain ⟨φ, hφhol, hφinj, hφmap, hφtrans, hφfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  obtain ⟨u, hu, hh⟩ := exists_harmonic_translation_coordinate p H φ G hφhol hGhol Ψ hG hφtrans
  refine ⟨u, hh, ?_, ?_⟩
  · exact positive_of_imaginary_coordinate_descent p φ G u hu
      (fun x => hpos (φ x) (hφmap x))
  · intro a b
    rw [hu, hu]
    exact imaginary_eq_iff_translation_orbit H φ hφinj hφtrans hφfull (G a) (G b)

/-- Explicit fibre-set form of the level/orbit correspondence. This is an
equality of whole level sets, not a declaration that a level is one leaf. -/
theorem level_preimage_eq_limit_orbit_preimage (p : DiscCover M)
    (H : ClosedSubgroup DiscAut) (G : unitDisc → unitDisc) (u : M → ℝ)
    (hlevels : ∀ a b : unitDisc, u (p.projection a) = u (p.projection b) ↔
      ∃ γ : H, γ.val.val (G a) = G b) (a : unitDisc) :
    p.projection ⁻¹' {y | u y = u (p.projection a)} =
      G ⁻¹' {v | ∃ γ : H, γ.val.val (G a) = v} := by
  ext b
  change u (p.projection b) = u (p.projection a) ↔ ∃ γ : H, γ.val.val (G a) = G b
  exact eq_comm.trans (hlevels a b)

end MCWDClassification
