module
public import MCWDClassification.RadialEscapingEnds
public import MCWDClassification.RadialStolzEndEquivalence

@[expose] public section
open Set Filter AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- The usual radial parametrisation is continuous as a map into the disc. -/
theorem continuous_discRadiusPoint (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    Continuous (discRadiusPoint ζ hζ) := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const

/-- A radius followed by the actual covering projection, with continuity verified. -/
def coverRadialPath
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    C(Ico (0 : ℝ) 1, M) :=
  ⟨fun r => p.projection (discRadiusPoint ζ hζ r),
    p.holomorphic.continuous.comp (continuous_discRadiusPoint ζ hζ)⟩

/-- The remaining scalar radial-limit input gives unique radial ends for
almost every boundary direction of the covering. The scalar input is explicit. -/
theorem ae_unique_radial_end_of_truncatedGreen_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : RiemannDynamics.HasGreenFunction q)
    [MeasurableSpace Circle] (μ : Measure Circle)
    (hlim : ∀ᵐ ζ : Circle ∂μ,
      Tendsto (fun r => truncatedGreenPotential q
        (p.projection (discRadiusPoint (ζ : ℂ) (by simp) r))) radialApproach (𝓝 0)) :
    ∀ᵐ ζ : Circle ∂μ, ∃! e : SurfaceEnd M,
      SurfaceEnd.TendsToEndAlong
        (fun r => p.projection (discRadiusPoint (ζ : ℂ) (by simp) r)) radialApproach e := by
  filter_upwards [hlim] with ζ hζ
  exact existsUnique_end_of_radial_truncatedGreen_zero hG
    (coverRadialPath p (ζ : ℂ) (by simp)) hζ

/-- Combine scalar radial vanishing, the covering path, and the paper's
bounded-distance radial-to-Stolz argument. This does not assert radial vanishing. -/
theorem ae_stolz_end_of_truncatedGreen_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : RiemannDynamics.HasGreenFunction q)
    [MeasurableSpace Circle] (μ : Measure Circle)
    (hlim : ∀ᵐ ζ : Circle ∂μ,
      Tendsto (fun r => truncatedGreenPotential q
        (p.projection (discRadiusPoint (ζ : ℂ) (by simp) r))) radialApproach (𝓝 0)) :
    ∀ᵐ ζ : Circle ∂μ, ∃ e : SurfaceEnd M, ∀ C : ℝ, 0 ≤ C →
      SurfaceEnd.TendsToEndAlong p.projection (stolzApproach (ζ : ℂ) C) e := by
  apply ae_stolz_end_limit_of_ae_radial_end_limit p μ
  filter_upwards [ae_unique_radial_end_of_truncatedGreen_zero p hG μ hlim] with ζ hζ
  exact hζ.exists

end MCWDClassification
