module
public import MCWDClassification.Sections.Section05PositiveBoundary

@[expose] public section
open Set Filter Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- The first inner-function step in the proof of Theorem 5.5. Properness
and the now-proved positive-boundary end theorem establish unimodular limits
of each actual preferred lift; no a.e. end or radial-limit hypothesis remains. -/
theorem PreferredDiscLift.ae_unimodular_radial_limits_of_thin_proper_map
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (n : ℕ) (hp : IsProperMap (F.map n)) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      Tendsto (fun r => (P.map n
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)) radialApproach (𝓝 w) := by
  let : NoncompactSpace (F.U n) := F.noncompact_of_thin_noncontracting hF hthin n
  have hends := MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction
    (P.cover n) (F.hasGreenFunction_of_thin_noncontracting hF hthin n (F.orbit z n))
  apply P.ae_unimodular_radial_limits_of_proper_map_and_ends n hp
  filter_upwards [hends] with θ hθ
  exact hθ.exists

end MCWDClassification
