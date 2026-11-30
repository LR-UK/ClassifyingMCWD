module
public import MCWDClassification.CoverHarmonicDescent
public import BoundedWanderingDomains.Surfaces.PlaneReading
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The imaginary part of a nonconstant holomorphic disc function cannot
be constant, by the existing open-mapping theorem. -/
theorem disc_holomorphic_constant_of_im_constant (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (c : ℝ)
    (him : ∀ x, (h x).im = c) : ∃ b : ℂ, ∀ x, h x = b := by
  have hd : DifferentiableOn ℂ (planeExtension h) (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn hh
  have ha : AnalyticOnNhd ℂ (planeExtension h) (ball (0 : ℂ) 1) :=
    hd.analyticOnNhd isOpen_ball
  have hi : ∀ x ∈ ball (0 : ℂ) 1, (planeExtension h x).im = c := by
    intro x hx
    rw [show planeExtension h x = h (⟨x, hx⟩ : unitDisc) from
      planeExtension_coe h (⟨x, hx⟩ : unitDisc)]
    exact him (⟨x, hx⟩ : unitDisc)
  have hc : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  obtain ⟨b, hb⟩ := ha.eq_const_of_im_eq_const hi isOpen_ball hc
  exact ⟨b, fun x => by simpa only [planeExtension_coe] using hb x x.property⟩

/-- A descended imaginary part remains nonconstant when the holomorphic
function on the cover is nonconstant. -/
theorem nonconstant_of_cover_imaginary_descent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ b : ℂ, ∀ x, h x = b) (u : M → ℝ)
    (hu : ∀ x, u (p.projection x) = (h x).im) : ¬ ∃ c : ℝ, ∀ y, u y = c := by
  rintro ⟨c, hc⟩
  apply hn
  apply disc_holomorphic_constant_of_im_constant h hh c
  intro x
  rw [← hu, hc]

/-- Injectivity of the conjugating coordinate transfers nonconstancy of G
to the holomorphic potential used in Theorem 5.1. -/
theorem coordinate_comp_nonconstant (φ : unitDisc → ℂ) (hinj : Injective φ)
    (G : unitDisc → unitDisc) (hG : ¬ ∃ a : unitDisc, ∀ x, G x = a) :
    ¬ ∃ b : ℂ, ∀ x, φ (G x) = b := by
  rintro ⟨b, hb⟩
  apply hG
  exact ⟨G discZero, fun x => hinj ((hb x).trans (hb discZero).symm)⟩

end MCWDClassification
