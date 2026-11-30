module
public import MCWDClassification.SingularAnalyticFoliations
public import MCWDClassification.HarmonicLevelComponents

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The harmonic functions and their analytic level foliations assembled
from the paper's preceding translation-group and nonconstant limit-map
data. Recursion, orbit levels, forward leaf mapping and affine uniqueness
hold for the same chosen sequence. Contraction and the held range clause
are not substituted by assumptions or asserted here. -/
theorem exists_harmonic_foliation_sequence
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
    ∃ (u : ∀ n, C(F.U n, ℝ)) (C : ∀ n, SingularAnalyticFoliation (F.U n)), ∀ n,
      RiemannDynamics.MHarmonicOn (u n) univ ∧
      (∀ y, 0 < u n y) ∧
      (∀ y, u n y = u (n + 1) (F.map n y)) ∧
      (∀ a b : unitDisc, u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
        ∃ γ : H, γ.val.val (G n a) = G n b) ∧
      (∃ x y : F.U n, u n x ≠ u n y) ∧
      (∀ x, (C n).leaf x = levelComponent (u n : F.U n → ℝ) x) ∧
      (∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
      ∀ v : F.U n → ℝ, RiemannDynamics.MHarmonicOn v univ →
        (∀ x y, u n x = u n y → v x = v y) →
        ∃ a b : ℝ, ∀ y, v y = a * u n y + b := by
  obtain ⟨Ω, hconj, hpos⟩ : ∃ Ω : Set ℂ,
      ConformallyConjugateToTranslations H Ω ∧ ∀ v ∈ Ω, 0 < v.im := by
    rcases hmodels with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, hh, fun _ hv => hv⟩
    · exact ⟨translationStrip height, hh, fun _ hv => hv.1⟩
  obtain ⟨φ, hφhol, hφinj, hφmap, hφtrans, hφfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  let cG (n : ℕ) : C(unitDisc, unitDisc) := ⟨G n, (hGhol n).continuous⟩
  have hex (n : ℕ) : ∃ (u : C(F.U n, ℝ)) (C : SingularAnalyticFoliation (F.U n)),
      (∀ x, u ((L.cover n).projection x) = (φ (G n x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ ∧
      ∀ x, C.leaf x = levelComponent (u : F.U n → ℝ) x :=
    exists_harmonic_translation_coordinate_foliation (L.cover n) H φ (cG n)
      hφhol hφinj (hGhol n) (hGn n) (Ψ n) (hG n) hφtrans
  choose u C hu hh hC using hex
  have hr := descended_coordinate_recursion F z L φ G (fun n => u n) hu hrec
  have hl (n : ℕ) (a b : unitDisc) :
      u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
        ∃ γ : H, γ.val.val (G n a) = G n b := by
    rw [hu, hu]
    exact imaginary_eq_iff_translation_orbit H φ hφinj hφtrans hφfull (G n a) (G n b)
  refine ⟨u, C, fun n => ?_⟩
  have hn := nonconstant_of_translation_orbit_levels (L.cover n) H Ω hconj
    (G n) (hGhol n) (hGn n) (u n) (hl n)
  refine ⟨hh n, ?_, hr n, hl n, hn, hC n, ?_, ?_⟩
  · exact positive_of_imaginary_coordinate_descent (L.cover n) φ (G n) (u n)
      (hu n) (fun x => hpos (φ x) (hφmap x))
  · intro x
    rw [hC n x, hC (n + 1) (F.map n x)]
    exact system_mapsTo_levelComponent F (fun n => u n) hr n x
  · intro v hv hlevels
    exact affine_relation_of_surface_harmonic_levels (L.cover n) (u n) v (hh n) hv hn hlevels

end MCWDClassification
