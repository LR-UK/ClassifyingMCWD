module
public import MCWDClassification.NormalizedHarmonicModels
public import MCWDClassification.NormalizedContractingFoliations
public import MCWDClassification.HarmonicSequenceContractionUniqueness
public import MCWDClassification.SurfaceHarmonicLeafUniqueness

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The harmonic construction assembled from the paper's preceding limit data.
The translation classification is an explicit upstream hypothesis, so this is
not yet an unconditional proof of the numbered Theorem 5.1. -/
theorem exists_normalized_contracting_harmonic_sequence
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height))
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hGn : ∀ n, ¬ ∃ a : unitDisc, ∀ x, G n x = a)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (ht : TendstoLocallyUniformly G id atTop)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (L.map n x)) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (C : ∀ n, SingularAnalyticFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ x, 0 < u n x) ∧ (∀ x, u n x = u (n + 1) (F.map n x)) ∧
        (∃ x y, u n x ≠ u n y) ∧
        (∀ x, (C n).leaf x = levelComponent (u n : F.U n → ℝ) x) ∧
        ∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
      (∀ k a x y, x ∈ (C k).leaf a → y ∈ (C k).leaf a →
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
      ((ConformallyConjugateToTranslations H translationHalfPlane ∧
          (⋃ n, range (u n)) = Ioi (0 : ℝ)) ∨
        (∃ height : ℝ, 0 < height ∧
          ConformallyConjugateToTranslations H (translationStrip height) ∧
          (⋃ n, range (u n)) = Ioo (0 : ℝ) 1)) ∧
      ∀ v : ∀ n, F.U n → ℝ,
        (∀ n, RiemannDynamics.MHarmonicOn (v n) univ) →
        (∀ n x, v n x = v (n + 1) (F.map n x)) →
        ((∀ n x, levelComponent (u n : F.U n → ℝ) x = levelComponent (v n) x) ↔
          ∃ a b : ℝ, a ≠ 0 ∧ ∀ n x, v n x = a * u n x + b) := by
  have hex : ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ x, 0 < u n x) ∧ (∀ x, u n x = u (n + 1) (F.map n x)) ∧
        ∀ a b, u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
          ∃ γ : H, γ.val.val (G n a) = G n b) ∧
      ((ConformallyConjugateToTranslations H translationHalfPlane ∧
          (⋃ n, range (u n)) = Ioi (0 : ℝ)) ∨
        ∃ height : ℝ, 0 < height ∧
          ConformallyConjugateToTranslations H (translationStrip height) ∧
          (⋃ n, range (u n)) = Ioo (0 : ℝ) 1) := by
    rcases hmodels with hh | ⟨height, hh, hc⟩
    · obtain ⟨u, hu, hr⟩ := exists_halfPlane_harmonic_sequence_normalized
        F z L H hh G hGhol ht Ψ hG hrec
      exact ⟨u, hu, Or.inl ⟨hh, hr⟩⟩
    · obtain ⟨u, hu, hr⟩ := exists_strip_harmonic_sequence_normalized
        F z L H height hh hc G hGhol ht Ψ hG hrec
      exact ⟨u, hu, Or.inr ⟨height, hh, hc, hr⟩⟩
  obtain ⟨u, hu, hrange⟩ := hex
  have hl := fun n => (hu n).2.2.2
  obtain ⟨C, hc, hmap, hcontract⟩ := exists_contracting_foliations_for_orbit_levels
    F z L H hmodels hgroups G hGhol hGn hlim Ψ hG hrec (fun n => u n) hl
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, ConformallyConjugateToTranslations H Ω := by
    rcases hmodels with hh | ⟨height, hh, h⟩
    · exact ⟨translationHalfPlane, hh⟩
    · exact ⟨translationStrip height, h⟩
  obtain ⟨hn, hdist, _⟩ := harmonic_sequence_contraction_and_uniqueness
    F z L H Ω hΩ hgroups G hGhol hGn hlim (fun n => u n)
    (fun n => (hu n).1) (fun n => (hu n).2.2.1) hl
  refine ⟨u, C, (fun n => ⟨(hu n).1, (hu n).2.1, (hu n).2.2.1,
    hn n, hc n, hmap n⟩), hdist, hcontract, hrange, ?_⟩
  intro v hv hvr
  exact harmonic_sequence_leaves_iff_common_nonzero_affine F L.cover
    (fun n => u n) v (fun n => (hu n).1) hv hn
    (fun n => (hu n).2.2.1) hvr

end MCWDClassification
