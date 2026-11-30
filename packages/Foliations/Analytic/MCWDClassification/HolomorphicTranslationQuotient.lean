module
public import MCWDClassification.TranslationSurfaceModel
public import MCWDClassification.CoverHarmonicDescent

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Holomorphicity descends through the actual universal covering, using
its holomorphic local inverse sections. -/
theorem mdifferentiable_of_cover_descent (p : DiscCover M)
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (f : M → ℂ) (hf : ∀ x, f (p.projection x) = h x) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro y
  obtain ⟨a, rfl⟩ := p.surjective y
  obtain ⟨e, ha, hep⟩ := p.covering.isLocalHomeomorph a
  have he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
    rw [← hep]
    exact p.holomorphic.mdifferentiableOn
  have hi := AreaDeficit.Surfaces.mdifferentiableOn_symm he
  have hay : p.projection a ∈ e.target := by
    simpa only [hep] using e.map_source ha
  have hlocal := (hh (e.symm (p.projection a))).comp (p.projection a)
    ((hi _ hay).mdifferentiableAt (e.open_target.mem_nhds hay))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hay] with w hw
  have hpw : p.projection (e.symm w) = w := by
    rw [hep]
    exact e.right_inv hw
  simpa only [hpw, comp_apply] using hf (e.symm w)

/-- The exponential quotient homeomorphism is holomorphic in the surface
coordinate, not only a topological classification of the annulus. -/
theorem surface_holomorphic_homeomorph_of_translation_period
    (p : DiscCover M) (Ω A : Set ℂ) (hΩ : IsOpen Ω)
    (E : unitDisc ≃ₜ Ω)
    (hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc => (E z : ℂ)))
    (t : ℝ) (ht : t ≠ 0) (him : translationExp t '' Ω = A)
    (hperiod : ∀ a b : unitDisc, p.projection a = p.projection b ↔
      ∃ n : ℤ, (E b : ℂ) = (E a : ℂ) + ((n • t : ℝ) : ℂ)) :
    ∃ Q : M ≃ₜ A,
      (∀ z : unitDisc, (Q (p.projection z) : ℂ) = translationExp t (E z)) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun y : M => (Q y : ℂ)) := by
  obtain ⟨Q, hQ⟩ := surface_homeomorph_of_translation_period p Ω A hΩ E t ht him hperiod
  refine ⟨Q, hQ, ?_⟩
  exact mdifferentiable_of_cover_descent p (fun z => translationExp t (E z))
    ((differentiable_translationExp t).mdifferentiable.comp hE)
    (fun y => (Q y : ℂ)) hQ
end MCWDClassification
