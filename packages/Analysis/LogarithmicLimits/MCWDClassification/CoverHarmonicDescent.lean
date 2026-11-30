module
public import MCWDClassification.SurfaceHarmonicCoordinates
public import MCWDClassification.ImaginaryCoordinateDescent
public import BoundedWanderingDomains.Surfaces.HolomorphicLifting

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Harmonicity of the descended imaginary coordinate, as used at line 1133.
The cover supplies local inverse sections; their holomorphicity is reused
from BoundedWanderingDomains. No global complex potential is assumed on M. -/
theorem mharmonicOn_of_cover_imaginary_descent (p : DiscCover M)
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (u : M → ℝ) (hu : ∀ x, u (p.projection x) = (h x).im) :
    RiemannDynamics.MHarmonicOn u univ := by
  intro y _
  obtain ⟨a, rfl⟩ := p.surjective y
  obtain ⟨e, ha, hep⟩ := p.covering.isLocalHomeomorph a
  have he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
    rw [← hep]
    exact p.holomorphic.mdifferentiableOn
  have hei := AreaDeficit.Surfaces.mdifferentiableOn_symm he
  have hloc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (h ∘ e.symm) e.target := by
    intro w hw
    exact ((hh (e.symm w)).comp w
      ((hei w hw).mdifferentiableAt (e.open_target.mem_nhds hw))).mdifferentiableWithinAt
  have hread : ∀ w ∈ e.target, u w = ((h ∘ e.symm) w).im := by
    intro w hw
    have hpw : p.projection (e.symm w) = w := by
      rw [hep]
      exact e.right_inv hw
    simpa only [hpw, comp_apply] using hu (e.symm w)
  apply mharmonicAt_of_local_imaginary_coordinate e.open_target hloc hread
  simpa only [hep] using e.map_source ha

/-- A deck-invariant imaginary part of a holomorphic function has a unique
continuous descent, and this descent is harmonic in the existing surface sense. -/
theorem exists_harmonic_imaginary_descent (p : DiscCover M)
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinv : ∀ γ : discDeckGroup p, ∀ x, (h (γ.val.val x)).im = (h x).im) :
    ∃ u : C(M, ℝ), (∀ x, u (p.projection x) = (h x).im) ∧
      RiemannDynamics.MHarmonicOn u univ := by
  let g : C(unitDisc, ℝ) := ⟨fun x => (h x).im, Complex.continuous_im.comp hh.continuous⟩
  obtain ⟨u, hu, _⟩ := existsUnique_continuousMap_of_deckInvariant p g hinv
  exact ⟨u, hu, mharmonicOn_of_cover_imaginary_descent p h hh u hu⟩

/-- The harmonic version of the translation-coordinate construction in
Theorem 5.1. Translation and equivariance are inputs from the limit-group
construction, not assumptions of harmonicity of the desired function. -/
theorem exists_harmonic_translation_coordinate (p : DiscCover M)
    (H : ClosedSubgroup DiscAut) (φ : C(unitDisc, ℂ)) (G : C(unitDisc, unitDisc))
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x))
    (hφ : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) :
    ∃ u : C(M, ℝ), (∀ x, u (p.projection x) = (φ (G x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ := by
  obtain ⟨u, hu, _⟩ := existsUnique_imaginary_coordinate_descent p H φ G Ψ hG hφ
  exact ⟨u, hu, mharmonicOn_of_cover_imaginary_descent p (φ ∘ G)
    (hφhol.comp hGhol) u hu⟩

end MCWDClassification
