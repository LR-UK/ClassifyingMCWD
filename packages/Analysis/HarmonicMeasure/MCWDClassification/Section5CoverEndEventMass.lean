module
public import MCWDClassification.Section5HarmonicBoundaryIdentification
public import MCWDClassification.Section5CoordinateEndLimits

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
namespace MCWDClassification

/-- Boundary directions of a universal disc cover whose non-tangential
surface-end limit lies in E. The same end must work for every fixed Stolz
bound. The radial equivalent is proved below. No measurability assertion
about an arbitrary end set E is incorporated into the definition. -/
def DiscCover.endLimitDirections
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (E : Set (SurfaceEnd M)) : Set ℂ :=
  {ζ | ‖ζ‖ = 1 ∧ ∃ e ∈ E, ∀ C : ℝ, 0 ≤ C →
    SurfaceEnd.TendsToEndAlong p.projection (stolzApproach ζ C) e}

/-- The cover-based end-event mass, viewed from the specified disc lift.
It uses the already defined Poisson harmonic measure on actual covering
boundary directions. Cover/lift independence is not asserted for arbitrary
E; Theorem5.5 establishes the needed intrinsic values for its particular
lower and upper end sets. -/
def DiscCover.endEventMass
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (z : unitDisc) (E : Set (SurfaceEnd M)) : ℝ≥0∞ :=
  discPoissonHarmonicMeasure z (MCWDClassification.DiscCover.endLimitDirections p E)

/-- Almost-everywhere equal boundary events have the same Poisson harmonic
mass, without an extra public measurability assumption on the events. -/
theorem discPoissonHarmonicMeasure_congr_ae_angle (z : unitDisc) (S T : Set ℂ)
    (h : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ S ↔ circleMap 0 1 θ ∈ T) :
    discPoissonHarmonicMeasure z S = discPoissonHarmonicMeasure z T := by
  apply measure_congr
  exact (ae_discPoissonHarmonicMeasure_of_ae_angle z (fun ζ => ζ ∈ S ↔ ζ ∈ T) h).mono
    (fun ζ hζ => propext hζ)

/-- The direction event is exactly the radial-end event as well. -/
theorem DiscCover.mem_endLimitDirections_iff_radial
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (E : Set (SurfaceEnd M)) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ζ ∈ MCWDClassification.DiscCover.endLimitDirections p E ↔
      ∃ e ∈ E, SurfaceEnd.TendsToEndAlong
        (fun r => p.projection (discRadiusPoint ζ hζ r)) radialApproach e := by
  constructor
  · rintro ⟨_, e, heE, he⟩
    exact ⟨e, heE, (radial_end_limit_iff_stolz_end_limits p ζ hζ e).mpr he⟩
  · rintro ⟨e, heE, he⟩
    exact ⟨hζ, e, heE, (radial_end_limit_iff_stolz_end_limits p ζ hζ e).mp he⟩

/-- End-direction events respect unions of actual intrinsic end sets. -/
theorem DiscCover.endLimitDirections_union
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (E F : Set (SurfaceEnd M)) :
    MCWDClassification.DiscCover.endLimitDirections p (E ∪ F) =
      MCWDClassification.DiscCover.endLimitDirections p E ∪
        MCWDClassification.DiscCover.endLimitDirections p F := by
  ext ζ
  constructor
  · rintro ⟨hn, e, heE | heF, he⟩
    · exact Or.inl ⟨hn, e, heE, he⟩
    · exact Or.inr ⟨hn, e, heF, he⟩
  · rintro (⟨hn, e, heE, he⟩ | ⟨hn, e, heF, he⟩)
    · exact ⟨hn, e, Or.inl heE, he⟩
    · exact ⟨hn, e, Or.inr heF, he⟩

/-- Every end-event mass is at most one. -/
theorem DiscCover.endEventMass_le_one
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (z : unitDisc) (E : Set (SurfaceEnd M)) :
    MCWDClassification.DiscCover.endEventMass p z E ≤ 1 := by
  exact (measure_mono (subset_univ _)).trans_eq (discPoissonHarmonicMeasure_univ z)

/-- Full-angle end convergence into E gives its exact event mass at every
lift point. No measurability of E is assumed or needed for this full-mass fact. -/
theorem DiscCover.endEventMass_eq_one_of_ae_stolz_end
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (z : unitDisc) (E : Set (SurfaceEnd M))
    (h : ∀ᵐ θ : ℝ, ∃ e ∈ E, ∀ C : ℝ, 0 ≤ C →
      SurfaceEnd.TendsToEndAlong p.projection (stolzApproach (circleMap 0 1 θ) C) e) :
    MCWDClassification.DiscCover.endEventMass p z E = 1 := by
  apply discPoissonHarmonicMeasure_eq_one_of_ae_angle
  filter_upwards [h] with θ hθ
  exact ⟨by simp, hθ⟩

/-- A boundary event avoided at almost every angle has zero event mass. -/
theorem DiscCover.endEventMass_eq_zero_of_ae_avoid
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (z : unitDisc) (E : Set (SurfaceEnd M))
    (h : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∉ MCWDClassification.DiscCover.endLimitDirections p E) :
    MCWDClassification.DiscCover.endEventMass p z E = 0 := by
  have heq := discPoissonHarmonicMeasure_congr_ae_angle z
    (MCWDClassification.DiscCover.endLimitDirections p E) ∅ (h.mono (fun θ hθ => by simp [hθ]))
  exact heq.trans measure_empty

end MCWDClassification
