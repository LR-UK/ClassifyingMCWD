module
public import MCWDClassification.ShiftedHarmonicContraction
public import MCWDClassification.HarmonicSequenceAffineEquivalence
public import MCWDClassification.HarmonicSequenceUniqueness

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The sequence supplied by the normalized model construction inherits
nonconstancy, the all-times contraction criterion and one common nonconstant
affine uniqueness relation. No new choice of harmonic functions is made. -/
theorem harmonic_sequence_contraction_and_uniqueness
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hGn : ∀ n, ¬ ∃ a : unitDisc, ∀ x, G n x = a)
    (hlim : ∀ k, TendstoLocallyUniformly
      (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (u : ∀ n, F.U n → ℝ)
    (hu : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hr : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hl : ∀ n a b, u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
      ∃ γ : H, γ.val.val (G n a) = G n b) :
    (∀ n, ∃ x y, u n x ≠ u n y) ∧
    (∀ k x y, u k x = u k y ↔
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
    ∀ v : ∀ n, F.U n → ℝ,
      (∀ n, RiemannDynamics.MHarmonicOn (v n) univ) →
      (∀ n x, v n x = v (n + 1) (F.map n x)) →
      ((∀ n x y, u n x = u n y ↔ v n x = v n y) ↔
        ∃ a b : ℝ, a ≠ 0 ∧ ∀ n x, v n x = a * u n x + b) := by
  have hn : ∀ n, ∃ x y, u n x ≠ u n y := fun n =>
    nonconstant_of_translation_orbit_levels (L.cover n) H Ω hconj
      (G n) (hGhol n) (hGn n) (u n) (hl n)
  refine ⟨hn, ?_, ?_⟩
  · exact L.level_eq_iff_shifted_orbitDistance_tendsto_zero G hlim H hgroups u hl
  · intro v hv hvr
    exact harmonic_sequence_levels_iff_common_nonzero_affine F L.cover u v hu hv hn hr hvr

end MCWDClassification
