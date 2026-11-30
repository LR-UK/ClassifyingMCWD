module
public import MCWDClassification.HolomorphicTranslationCoordinates

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A full real-translation conjugacy identifies group orbits with horizontal
coordinate levels. This is the set-level identification used in Theorem 5.1;
it does not identify connected leaves of a singular foliation by definition. -/
theorem imaginary_eq_iff_translation_orbit (H : ClosedSubgroup DiscAut)
    (φ : unitDisc → ℂ) (hinj : Injective φ)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (a b : unitDisc) : (φ a).im = (φ b).im ↔ ∃ γ : H, γ.val.val a = b := by
  constructor
  · intro hab
    obtain ⟨γ, hγ⟩ := hfull ((φ b).re - (φ a).re)
    refine ⟨γ, hinj ?_⟩
    rw [hγ]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re]
      ring
    · simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hab
  · rintro ⟨γ, rfl⟩
    obtain ⟨t, ht⟩ := htrans γ
    rw [ht]
    simp

/-- Retain injectivity and both group inclusions when extracting the actual
holomorphic coordinate from the paper's conformal conjugacy. -/
theorem exists_full_holomorphic_translation_coordinate (H : ClosedSubgroup DiscAut)
    (Ω : Set ℂ) (h : ConformallyConjugateToTranslations H Ω) :
    ∃ φ : C(unitDisc, ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧
      Injective φ ∧ (∀ x, φ x ∈ Ω) ∧
      (∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, ht, hfull⟩ := h
  let c : C(unitDisc, ℂ) := ⟨fun z => φ z,
    hφ.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)⟩
  refine ⟨c, ?_, ?_, (fun x => hmφ x.property), ?_, ?_⟩
  · intro x
    exact (hφ x x.property).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiable_subtype_val unitDisc x)
  · intro a b hab
    apply Subtype.ext
    have he := congrArg ψ hab
    change ψ (φ a) = ψ (φ b) at he
    simpa only [hl a a.property, hl b b.property] using he
  · intro γ
    exact ht γ.val γ.property
  · intro t
    obtain ⟨γ, hγ, htγ⟩ := hfull t
    exact ⟨⟨γ, hγ⟩, htγ⟩

end MCWDClassification
