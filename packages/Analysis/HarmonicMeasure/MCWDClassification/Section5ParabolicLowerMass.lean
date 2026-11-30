module
public import MCWDClassification.Section5IntrinsicEndIndicator

@[expose] public section
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace MCWDClassification

/-- The parabolic lower-end set has full harmonic event mass without a
genus or disjointness assumption. This is the existing radial-end argument,
with the union removed from its conclusion. -/
theorem DiscCover.lower_endEventMass_eq_one_of_radial_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) (u : M → ℝ)
    (hzero : ∀ᵐ θ : ℝ, Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r)))
      radialApproach (𝓝 0))
    (z : unitDisc) :
    MCWDClassification.DiscCover.endEventMass p z
      {e : SurfaceEnd M | e.HasCurveLimit u (𝓝 0)} = 1 := by
  have hends := MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction p hG
  apply MCWDClassification.DiscCover.endEventMass_eq_one_of_ae_stolz_end
  filter_upwards [hends, hzero] with θ he hz
  obtain ⟨E, hE, _⟩ := he
  refine ⟨E, ?_, (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) E).mp hE⟩
  exact MCWDClassification.DiscCover.hasCurveLimit_of_radial_coordinate_limit
    p (circleMap 0 1 θ) (by simp) E u (𝓝 0) hE hz

end MCWDClassification
