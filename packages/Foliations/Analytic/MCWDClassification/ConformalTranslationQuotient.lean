module
public import MCWDClassification.HolomorphicTranslationQuotient

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The actual exponential quotient is a conformal coordinate onto its
image: both the coordinate and its inverse are holomorphic. -/
theorem surface_conformal_coordinate_of_translation_period
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (Ω A : Set ℂ) (hΩ : IsOpen Ω)
    (E : unitDisc ≃ₜ Ω)
    (hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc => (E z : ℂ)))
    (t : ℝ) (ht : t ≠ 0) (him : translationExp t '' Ω = A)
    (hperiod : ∀ a b : unitDisc, p.projection a = p.projection b ↔
      ∃ n : ℤ, (E b : ℂ) = (E a : ℂ) + ((n • t : ℝ) : ℂ)) :
    ∃ e : OpenPartialHomeomorph M ℂ,
      e.source = univ ∧ e.target = A ∧
      (∀ z : unitDisc, e (p.projection z) = translationExp t (E z)) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  obtain ⟨Q, hQ, hhol⟩ := surface_holomorphic_homeomorph_of_translation_period
    p Ω A hΩ E hE t ht him hperiod
  have hA : IsOpen A := by
    rw [← him]
    exact isOpenMap_translationExp t ht Ω hΩ
  let f : M → ℂ := fun y => (Q y : ℂ)
  have hf : IsOpenEmbedding f := hA.isOpenEmbedding_subtypeVal.comp Q.isOpenEmbedding
  let : Nonempty M := ⟨p.projection discZero⟩
  let e := hf.toOpenPartialHomeomorph f
  have hes : e.source = univ := rfl
  have het : e.target = A := by
    change f '' univ = A
    rw [image_univ]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact (Q y).property
    · intro hz
      exact ⟨Q.symm ⟨z, hz⟩, by simp [f]⟩
  have hehol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := hhol.mdifferentiableOn
  exact ⟨e, hes, het, hQ, hehol, AreaDeficit.Surfaces.mdifferentiableOn_symm hehol⟩
end MCWDClassification
