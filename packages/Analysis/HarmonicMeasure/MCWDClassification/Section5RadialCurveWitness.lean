module
public import MCWDClassification.CoverRadialGreenEnds
public import MCWDClassification.EndCurveLimits
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Complex AreaDeficit.Surfaces
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- A continuous real-line parametrization of radii approaching one. The
logistic parametrization stays strictly inside the disc at every real time. -/
theorem exists_continuous_radial_parameter :
    ∃ ρ : C(ℝ, Ico (0 : ℝ) 1), Tendsto ρ atTop radialApproach := by
  let ρ : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨1 / (1 + Real.exp (-t)), by
    constructor
    · positivity
    · apply (div_lt_one (by positivity : (0 : ℝ) < 1 + Real.exp (-t))).mpr
      linarith [Real.exp_pos (-t)]⟩
  have hc : Continuous ρ := by
    apply Continuous.subtype_mk
    exact continuous_const.div
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)) (fun t => by positivity)
  refine ⟨⟨ρ, hc⟩, ?_⟩
  apply tendsto_comap_iff.mpr
  change Tendsto (fun t : ℝ => 1 / (1 + Real.exp (-t))) atTop (𝓝 1)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_exp_neg_atTop_nhds_zero)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)
  convert! h using 1
  simp

/-- A radial end limit and a scalar radial limit supply exactly the continuous
real-line curve witness used to define the paper's lower and upper end sets. -/
theorem SurfaceEnd.HasCurveLimit.of_radial
    {X Z : Type*} [TopologicalSpace X] (γ : C(Ico (0 : ℝ) 1, X))
    (e : SurfaceEnd X) (u : X → Z) (l : Filter Z)
    (he : SurfaceEnd.TendsToEndAlong γ radialApproach e)
    (hu : Tendsto (u ∘ γ) radialApproach l) : SurfaceEnd.HasCurveLimit e u l := by
  obtain ⟨ρ, hρ⟩ := exists_continuous_radial_parameter
  refine ⟨γ.comp ρ, ?_, ?_⟩
  · intro K hK
    exact hρ.eventually (he K hK)
  · exact hu.comp hρ

/-- The curve witness specialised to the actual universal covering path. -/
theorem DiscCover.hasCurveLimit_of_radial_coordinate_limit
    {M Z : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : SurfaceEnd M)
    (u : M → Z) (l : Filter Z)
    (he : SurfaceEnd.TendsToEndAlong
      (fun r => p.projection (discRadiusPoint ζ hζ r)) radialApproach e)
    (hu : Tendsto (fun r => u (p.projection (discRadiusPoint ζ hζ r))) radialApproach l) :
    SurfaceEnd.HasCurveLimit e u l :=
  SurfaceEnd.HasCurveLimit.of_radial (coverRadialPath p ζ hζ) e u l he hu

end MCWDClassification


