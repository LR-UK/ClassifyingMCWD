module
public import MCWDClassification.RadialStolzEndLimits
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section
open Set Metric Filter AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold
namespace MCWDClassification

/-- The radius itself approaches its endpoint inside the Stolz region
with constant one. -/
theorem tendsto_discRadiusPoint_stolz_one (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    Tendsto (discRadiusPoint ζ hζ) radialApproach (stolzApproach ζ 1) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_comap_iff.mpr
    have hr : Tendsto (fun r : Ico (0 : ℝ) 1 => (r.val : ℂ)) radialApproach (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp tendsto_comap
    simpa only [Function.comp_def, discRadiusPoint, one_mul] using hr.mul_const ζ
  · apply tendsto_principal.mpr
    apply Eventually.of_forall
    intro r
    have hn : ‖(discRadiusPoint ζ hζ r : ℂ)‖ = r.val := by
      simp only [discRadiusPoint, norm_mul, hζ, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg r.property.1]
    have he : (discRadiusPoint ζ hζ r : ℂ) - ζ = ((r.val - 1 : ℝ) : ℂ) * ζ := by
      simp only [discRadiusPoint, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    change ‖(discRadiusPoint ζ hζ r : ℂ) - ζ‖ ≤ 1 * (1 - ‖(discRadiusPoint ζ hζ r : ℂ)‖)
    rw [he, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr r.property.2.le), hn]
    linarith

/-- Radial and non-tangential convergence to a specified end are equivalent
for the covering projection; non-tangential means every fixed Stolz bound. -/
theorem radial_end_limit_iff_stolz_end_limits
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : SurfaceEnd M) :
    SurfaceEnd.TendsToEndAlong
      (fun r => p.projection (discRadiusPoint ζ hζ r)) radialApproach e ↔
      ∀ C : ℝ, 0 ≤ C → SurfaceEnd.TendsToEndAlong p.projection (stolzApproach ζ C) e := by
  constructor
  · exact fun h C hC => radial_end_limit_implies_stolz_end_limit p ζ hζ e h C hC
  · intro h
    exact (h 1 zero_le_one).comp (tendsto_discRadiusPoint_stolz_one ζ hζ)

/-- The same full-measure set of radial end limits supplies non-tangential
end limits. This transports an almost-everywhere radial theorem and does
not assert that theorem without its separate potential-theoretic proof. -/
theorem ae_stolz_end_limit_of_ae_radial_end_limit
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    [MeasurableSpace Circle] (μ : Measure Circle)
    (hrad : ∀ᵐ ζ : Circle ∂μ, ∃ e : SurfaceEnd M,
      SurfaceEnd.TendsToEndAlong
        (fun r => p.projection (discRadiusPoint (ζ : ℂ) (by simp) r)) radialApproach e) :
    ∀ᵐ ζ : Circle ∂μ, ∃ e : SurfaceEnd M,
      ∀ C : ℝ, 0 ≤ C → SurfaceEnd.TendsToEndAlong p.projection (stolzApproach (ζ : ℂ) C) e := by
  filter_upwards [hrad] with ζ hζ
  obtain ⟨e, he⟩ := hζ
  exact ⟨e, (radial_end_limit_iff_stolz_end_limits p (ζ : ℂ) (by simp) e).mp he⟩

end MCWDClassification
