module
public import MCWDClassification.Section5NullBoundaryEvents

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
namespace MCWDClassification

/-- Null intersection suffices for the radial upper-end indicator comparison. -/
theorem DiscCover.ae_upper_end_indicator_of_radial_two_values_of_null_intersection
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) (u : M → ℝ)
    (a : unitDisc)
    (hnull : MCWDClassification.DiscCover.endEventMass p a
      ({e : SurfaceEnd M | e.HasCurveLimit u (𝓝 0)} ∩
       {e : SurfaceEnd M | e.HasCurveLimit u (𝓝 1)}) = 0)
    (hvalues : ∀ᵐ θ : ℝ, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c)) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach
      (𝓝 ((MCWDClassification.DiscCover.endLimitDirections p
        {e | e.HasCurveLimit u (𝓝 1)}).indicator (1 : ℂ → ℝ) (circleMap 0 1 θ))) := by
  have havoid := MCWDClassification.DiscCover.ae_avoid_end_intersection_of_mass_zero p a _ _ hnull
  filter_upwards [MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction p hG, hvalues, havoid]
    with θ he hval havoidθ
  obtain ⟨E, hE, hEunique⟩ := he
  obtain ⟨c, hc, hlim⟩ := hval
  have hcurve := MCWDClassification.DiscCover.hasCurveLimit_of_radial_coordinate_limit
    p (circleMap 0 1 θ) (by simp) E u (𝓝 c) hE hlim
  rcases hc with hc | hc
  · subst c
    have hnot : circleMap 0 1 θ ∉ MCWDClassification.DiscCover.endLimitDirections p
        {e | e.HasCurveLimit u (𝓝 1)} := by
      rintro ⟨_, E', hE'curve, hE'stolz⟩
      have hE'rad := (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) E').mpr hE'stolz
      have heq := hEunique E' hE'rad
      exact havoidθ ⟨by simp, E, ⟨hcurve, heq ▸ hE'curve⟩,
        (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) E).mp hE⟩
    simpa [Set.indicator, hnot] using hlim
  · subst c
    have hin : circleMap 0 1 θ ∈ MCWDClassification.DiscCover.endLimitDirections p
        {e | e.HasCurveLimit u (𝓝 1)} :=
      ⟨by simp, E, hcurve,
        (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) E).mp hE⟩
    simpa only [indicator_of_mem hin, Pi.one_apply] using hlim

/-- The author-selected hyperbolic formula under null intersection at one lift point. -/
theorem DiscCover.upper_endEventMass_eq_harmonic_value_of_radial_two_values_of_null_intersection
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) (u : M → ℝ)
    (hu : RiemannDynamics.MHarmonicOn u univ) (hbound : ∀ x, 0 < u x ∧ u x < 1)
    (a : unitDisc)
    (hnull : MCWDClassification.DiscCover.endEventMass p a
      ({e : SurfaceEnd M | e.HasCurveLimit u (𝓝 0)} ∩
       {e : SurfaceEnd M | e.HasCurveLimit u (𝓝 1)}) = 0)
    (hvalues : ∀ᵐ θ : ℝ, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c)) :
    NullMeasurableSet (MCWDClassification.DiscCover.endLimitDirections p
      {e | e.HasCurveLimit u (𝓝 1)}) WanderingDynamics.Paper.unitDiscAngularHarmonicMeasure ∧
      ∀ z : unitDisc, u (p.projection z) =
        (MCWDClassification.DiscCover.endEventMass p z {e | e.HasCurveLimit u (𝓝 1)}).toReal := by
  let U : ℂ → ℝ := u ∘ discMapExtension p.projection
  have hU : InnerProductSpace.HarmonicOnNhd U (ball 0 1) :=
    harmonicOnNhd_comp_surface_harmonic u hu (discMapExtension p.projection) _ isOpen_ball
      (discMapExtension_mdifferentiableOn p.projection p.holomorphic)
  have hUb : ∀ x ∈ ball (0 : ℂ) 1, |U x| ≤ 1 := by
    intro x hx
    have hxread : U x = u (p.projection ⟨x, hx⟩) := by
      exact congrArg u (discMapExtension_coe p.projection ⟨x, hx⟩)
    rw [hxread, abs_of_pos (hbound _).1]
    exact (hbound _).2.le
  have hind := MCWDClassification.DiscCover.ae_upper_end_indicator_of_radial_two_values_of_null_intersection p hG u a hnull hvalues
  have hlim : ∀ᵐ θ : ℝ, Tendsto
      (fun r : Ico (0 : ℝ) 1 => U ((r : ℂ) * circleMap 0 1 θ)) radialApproach
      (𝓝 ((MCWDClassification.DiscCover.endLimitDirections p
        {e | e.HasCurveLimit u (𝓝 1)}).indicator (1 : ℂ → ℝ) (circleMap 0 1 θ))) := by
    filter_upwards [hind] with θ hθ
    apply hθ.congr'
    exact Eventually.of_forall (fun r =>
      (congrArg u (discMapExtension_coe p.projection
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r))).symm)
  obtain ⟨hS, hm⟩ := bounded_harmonic_radial_indicator_identification U hU 1 zero_le_one hUb _ hlim
  refine ⟨hS, ?_⟩
  intro z
  simpa only [U, Function.comp_apply, discMapExtension_coe,
    MCWDClassification.DiscCover.endEventMass] using hm z


end MCWDClassification
