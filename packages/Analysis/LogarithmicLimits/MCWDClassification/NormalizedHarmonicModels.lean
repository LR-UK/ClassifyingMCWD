module
public import MCWDClassification.HarmonicSequenceNormalization

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem imaginary_image_halfPlane : Complex.im '' translationHalfPlane = Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨(y : ℂ) * Complex.I, by simpa [translationHalfPlane] using hy, by simp⟩

theorem imaginary_image_strip (h : ℝ) : Complex.im '' translationStrip h = Ioo (0 : ℝ) h := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨(y : ℂ) * Complex.I, by simpa [translationStrip] using hy, by simp⟩

/-- The positive harmonic sequence with the author's union range in the half-plane case. -/
theorem exists_halfPlane_harmonic_sequence_normalized
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hconj : ConformallyConjugateToTranslations H translationHalfPlane)
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (ht : TendstoLocallyUniformly G id atTop)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (L.map n x)) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ y, 0 < u n y) ∧
        (∀ y, u n y = u (n + 1) (F.map n y)) ∧
        ∀ a b : unitDisc,
          u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
            ∃ γ : H, γ.val.val (G n a) = G n b) ∧
      (⋃ n, range (u n)) = Ioi (0 : ℝ) := by
  obtain ⟨u, hu, hr⟩ := exists_harmonic_sequence_with_orbit_levels_and_range
    F z L H translationHalfPlane hconj (fun _ hv => hv)
    (imaginary_image_halfPlane.symm ▸ isOpen_Ioi) G hGhol ht Ψ hG hrec
  exact ⟨u, hu, hr.trans imaginary_image_halfPlane⟩

/-- One common strip normalization retains the orbit-level correspondence
and gives the union range (0,1) for the same harmonic sequence. -/
theorem exists_strip_harmonic_sequence_normalized
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (height : ℝ) (hh : 0 < height)
    (hconj : ConformallyConjugateToTranslations H (translationStrip height))
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (ht : TendstoLocallyUniformly G id atTop)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (L.map n x)) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ y, 0 < u n y) ∧
        (∀ y, u n y = u (n + 1) (F.map n y)) ∧
        ∀ a b : unitDisc,
          u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
            ∃ γ : H, γ.val.val (G n a) = G n b) ∧
      (⋃ n, range (u n)) = Ioo (0 : ℝ) 1 := by
  obtain ⟨u, hu, hr⟩ := exists_harmonic_sequence_with_orbit_levels_and_range
    F z L H (translationStrip height) hconj (fun _ hv => hv.1)
    ((imaginary_image_strip height).symm ▸ isOpen_Ioo) G hGhol ht Ψ hG hrec
  obtain ⟨v, hvread, hv, hvrange⟩ := normalize_positive_harmonic_sequence F u height hh
    (fun n => (hu n).1) (fun n => (hu n).2.1) (fun n => (hu n).2.2.1)
    (hr.trans (imaginary_image_strip height))
  refine ⟨v, ?_, hvrange⟩
  intro n
  refine ⟨(hv n).1, (hv n).2.1, (hv n).2.2.1, ?_⟩
  intro a b
  exact ((hv n).2.2.2.1 _ _).trans ((hu n).2.2.2 a b)

end MCWDClassification

