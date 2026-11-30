module
public import MCWDClassification.Section5CoverEndEventMass
public import MCWDClassification.Section5NullMeasurableBoundaryIdentification
public import MCWDClassification.SurfaceHarmonicPullback

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
namespace MCWDClassification

/-- Disjoint intrinsic lower/upper curve-end sets identify the actual scalar
radial data with the characteristic function of the upper-end direction
event. Uniqueness of the radial end comes from the proved positive-boundary
covering theorem, not an assumed boundary map. -/
theorem DiscCover.ae_upper_end_indicator_of_radial_two_values
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) (u : M → ℝ)
    (hdis : Disjoint {e : SurfaceEnd M | e.HasCurveLimit u (𝓝 0)}
      {e | e.HasCurveLimit u (𝓝 1)})
    (hvalues : ∀ᵐ θ : ℝ, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c)) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach
      (𝓝 ((MCWDClassification.DiscCover.endLimitDirections p
        {e | e.HasCurveLimit u (𝓝 1)}).indicator (1 : ℂ → ℝ) (circleMap 0 1 θ))) := by
  filter_upwards [MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction p hG, hvalues]
    with θ he hval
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
      exact disjoint_left.mp hdis hcurve (heq ▸ hE'curve)
    simpa [Set.indicator, hnot] using hlim
  · subst c
    have hin : circleMap 0 1 θ ∈ MCWDClassification.DiscCover.endLimitDirections p
        {e | e.HasCurveLimit u (𝓝 1)} :=
      ⟨by simp, E, hcurve,
        (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) E).mp hE⟩
    simpa only [indicator_of_mem hin, Pi.one_apply] using hlim

/-- Almost-everywhere scalar endpoint values place full harmonic event mass
on the union of the intrinsic lower/upper end sets, at every disc lift. -/
theorem DiscCover.endEventMass_union_eq_one_of_radial_two_values
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) (u : M → ℝ)
    (hvalues : ∀ᵐ θ : ℝ, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c))
    (z : unitDisc) :
    MCWDClassification.DiscCover.endEventMass p z
      ({e | e.HasCurveLimit u (𝓝 0)} ∪ {e | e.HasCurveLimit u (𝓝 1)}) = 1 := by
  have hvals : ∀ᵐ θ : ℝ, ∃ c ∈ ({0, 1} : Set ℝ), Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 c) := by
    filter_upwards [hvalues] with θ hθ
    obtain ⟨c, hc, ht⟩ := hθ
    exact ⟨c, by simpa only [mem_insert_iff, mem_singleton_iff] using hc, ht⟩
  apply MCWDClassification.DiscCover.endEventMass_eq_one_of_ae_stolz_end
  filter_upwards [MCWDClassification.DiscCover.ae_end_curveLimit_of_radial_values p hG u {0, 1} hvals]
    with θ hθ
  obtain ⟨E, hEstolz, c, hc, hcurve⟩ := hθ
  refine ⟨E, ?_, hEstolz⟩
  rcases hc with hc | hc
  · exact Or.inl (hc ▸ hcurve)
  · exact Or.inr ((mem_singleton_iff.mp hc) ▸ hcurve)

/-- The intrinsic hyperbolic upper-end event has the stated harmonic mass.
Its null-measurability is derived by the checked Fatou/Poisson indicator
specialization, with no measurable-end-event hypothesis. -/
theorem DiscCover.upper_endEventMass_eq_harmonic_value_of_radial_two_values
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) (u : M → ℝ)
    (hu : RiemannDynamics.MHarmonicOn u univ) (hbound : ∀ x, 0 < u x ∧ u x < 1)
    (hdis : Disjoint {e : SurfaceEnd M | e.HasCurveLimit u (𝓝 0)}
      {e | e.HasCurveLimit u (𝓝 1)})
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
  have hind := MCWDClassification.DiscCover.ae_upper_end_indicator_of_radial_two_values p hG u hdis hvalues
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

/-- In the parabolic case almost-everywhere lower-end convergence gives
full mass to the union and zero mass to the disjoint infinite upper end
set. No bounded harmonic potential or measurable-end assumption is used. -/
theorem DiscCover.parabolic_endEventMass_of_radial_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) (u : M → ℝ)
    (hdis : Disjoint {e : SurfaceEnd M | e.HasCurveLimit u (𝓝 0)}
      {e | e.HasCurveLimit u atTop})
    (hzero : ∀ᵐ θ : ℝ, Tendsto
      (fun r => u (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))) radialApproach (𝓝 0))
    (z : unitDisc) :
    MCWDClassification.DiscCover.endEventMass p z
      ({e | e.HasCurveLimit u (𝓝 0)} ∪ {e | e.HasCurveLimit u atTop}) = 1 ∧
    MCWDClassification.DiscCover.endEventMass p z {e | e.HasCurveLimit u atTop} = 0 := by
  have hends := MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction p hG
  constructor
  · apply MCWDClassification.DiscCover.endEventMass_eq_one_of_ae_stolz_end
    filter_upwards [hends, hzero] with θ he hz
    obtain ⟨E, hE, _⟩ := he
    refine ⟨E, Or.inl ?_, (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) E).mp hE⟩
    exact MCWDClassification.DiscCover.hasCurveLimit_of_radial_coordinate_limit
      p (circleMap 0 1 θ) (by simp) E u (𝓝 0) hE hz
  · apply MCWDClassification.DiscCover.endEventMass_eq_zero_of_ae_avoid
    filter_upwards [hends, hzero] with θ he hz
    obtain ⟨E, hE, hEu⟩ := he
    have hcurve := MCWDClassification.DiscCover.hasCurveLimit_of_radial_coordinate_limit
      p (circleMap 0 1 θ) (by simp) E u (𝓝 0) hE hz
    rintro ⟨_, E', hE'curve, hE'stolz⟩
    have hE'rad := (radial_end_limit_iff_stolz_end_limits p (circleMap 0 1 θ) (by simp) E').mpr hE'stolz
    have heq := hEu E' hE'rad
    exact disjoint_left.mp hdis hcurve (heq ▸ hE'curve)

end MCWDClassification
