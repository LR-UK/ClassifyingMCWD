module
public import MCWDClassification.SurfaceHarmonicPullback
public import MCWDClassification.HarmonicAffineFromRegularPoint
public import MCWDClassification.ImaginaryCoordinateNonconstant

@[expose] public section
open Set Function Metric InnerProductSpace AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Forward affine uniqueness on a surface uniformised by the disc. Pullback
uses the existing chart definition of harmonicity; the local-factor proof
on the connected disc is then descended using surjectivity of the cover. -/
theorem affine_relation_of_surface_harmonic_levels
    (p : DiscCover M) (u v : M → ℝ)
    (hu : RiemannDynamics.MHarmonicOn u univ)
    (hv : RiemannDynamics.MHarmonicOn v univ)
    (hnon : ∃ x y : M, u x ≠ u y)
    (hlevels : ∀ x y : M, u x = u y → v x = v y) :
    ∃ a b : ℝ, ∀ y, v y = a * u y + b := by
  let f := discMapExtension p.projection
  have hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball (0 : ℂ) 1) :=
    discMapExtension_mdifferentiableOn p.projection p.holomorphic
  have hun := harmonicOnNhd_comp_surface_harmonic u hu f _ isOpen_ball hf
  have hvn := harmonicOnNhd_comp_surface_harmonic v hv f _ isOpen_ball hf
  have hnc : ∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1,
      (u ∘ f) x ≠ (u ∘ f) y := by
    obtain ⟨x, y, hxy⟩ := hnon
    obtain ⟨a, ha⟩ := p.surjective x
    obtain ⟨b, hb⟩ := p.surjective y
    refine ⟨a, a.property, b, b.property, ?_⟩
    simpa [f, comp_apply, ha, hb] using hxy
  obtain ⟨a, b, hab⟩ := affine_relation_of_nonconstant_harmonic_levels
    (u ∘ f) (v ∘ f) (ball (0 : ℂ) 1) isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hun hvn hnc
    (fun x _ y _ hxy => hlevels (f x) (f y) hxy)
  refine ⟨a, b, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := p.surjective y
  simpa [f, comp_apply] using hab x.property

/-- Uniqueness applied directly to the imaginary-coordinate descent used
in Theorem 5.1. Harmonicity and nonconstancy of u are proved from the
holomorphic potential on the cover, rather than supplied as extra inputs. -/
theorem affine_relation_of_cover_imaginary_levels
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ b : ℂ, ∀ x, h x = b)
    (u v : M → ℝ) (hu : ∀ x, u (p.projection x) = (h x).im)
    (hv : RiemannDynamics.MHarmonicOn v univ)
    (hlevels : ∀ x y : M, u x = u y → v x = v y) :
    ∃ a b : ℝ, ∀ y, v y = a * u y + b := by
  have hnc := nonconstant_of_cover_imaginary_descent p h hh hn u hu
  have hex : ∃ x y : M, u x ≠ u y := by
    by_contra hfalse
    push Not at hfalse
    apply hnc
    exact ⟨u (p.projection discZero), fun y => hfalse y (p.projection discZero)⟩
  exact affine_relation_of_surface_harmonic_levels p u v
    (mharmonicOn_of_cover_imaginary_descent p h hh u hu) hv hex hlevels

end MCWDClassification
