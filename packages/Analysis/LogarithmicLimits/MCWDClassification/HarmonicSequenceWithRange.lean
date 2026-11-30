module
public import MCWDClassification.OntoTranslationCoordinates

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The same descended harmonic sequence has recursion, orbit levels and
exact union range. This keeps the coordinate witness throughout construction. -/
theorem exists_harmonic_sequence_with_orbit_levels_and_range
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hpos : ∀ v ∈ Ω, 0 < v.im) (hopen : IsOpen (Complex.im '' Ω))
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
      (⋃ n, range (u n)) = Complex.im '' Ω := by
  obtain ⟨φ, hφhol, hφinj, hφrange, hφtrans, hφfull⟩ :=
    exists_onto_holomorphic_translation_coordinate H Ω hconj
  have hφmap (x : unitDisc) : φ x ∈ Ω := hφrange ▸ mem_range_self x
  have himrange : range (fun x => (φ x).im) = Complex.im '' Ω := by
    rw [← hφrange, ← range_comp]
    rfl
  let cG (n : ℕ) : C(unitDisc, unitDisc) := ⟨G n, (hGhol n).continuous⟩
  have hex (n : ℕ) : ∃ u : C(F.U n, ℝ),
      (∀ x, u ((L.cover n).projection x) = (φ (G n x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ :=
    exists_harmonic_translation_coordinate (L.cover n) H φ (cG n)
      hφhol (hGhol n) (Ψ n) (hG n) hφtrans
  choose u hu hh using hex
  refine ⟨u, ?_, ?_⟩
  · intro n
    refine ⟨hh n, ?_, ?_, ?_⟩
    · exact positive_of_imaginary_coordinate_descent (L.cover n) φ (G n) (u n)
        (hu n) (fun x => hpos (φ x) (hφmap x))
    · exact descended_coordinate_recursion F z L φ G (fun n => u n) hu hrec n
    · intro a b
      rw [hu, hu]
      exact imaginary_eq_iff_translation_orbit H φ hφinj hφtrans hφfull (G n a) (G n b)
  · exact (descended_imaginary_union_range F L.cover G
      (fun n => (hGhol n).continuous) ht φ (himrange.symm ▸ hopen)
      (fun n => u n) hu).trans himrange

end MCWDClassification
