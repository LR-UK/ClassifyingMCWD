module
public import MCWDClassification.Section5BoundaryValueNull
public import FunctionTheory.Conformal.BlaschkeBoundaryDerivative

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Boundary-point fibres of an arbitrary holomorphic disc-valued function
are null. The proved pointed version applies after the existing Blaschke
factor at f(0), so no centring assumption remains. -/
theorem disc_valued_map_radial_limits_avoid_boundary_point_ae
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmap : MapsTo f (ball (0 : ℂ) 1) (ball 0 1)) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∀ᵐ θ : ℝ, ∀ w : ℂ,
      Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ) * circleMap 0 1 θ))
        radialApproach (𝓝 w) → w ≠ ξ := by
  let a := f 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hmap (show (0 : ℂ) ∈ ball 0 1 by simp))
  let Q := fun z => FunctionTheory.blaschkeFactor a (f z)
  have hQ : DifferentiableOn ℂ Q (ball 0 1) := by
    intro z hz
    exact ((FunctionTheory.analyticAt_blaschkeFactor_of_norm_le_one ha
      (mem_ball_zero_iff.mp (hmap hz)).le).comp ((hf.analyticOnNhd isOpen_ball) z hz)).differentiableWithinAt
  have hQbound : ∀ z ∈ ball (0 : ℂ) 1, ‖Q z‖ ≤ 1 := by
    intro z hz
    exact (FunctionTheory.norm_blaschkeFactor_lt_one ha (mem_ball_zero_iff.mp (hmap hz))).le
  have hQzero : Q 0 = 0 := by simp [Q, a, FunctionTheory.blaschkeFactor]
  have hnξ : ‖FunctionTheory.blaschkeFactor a ξ‖ = 1 :=
    FunctionTheory.norm_blaschkeFactor_eq_one ha hξ
  filter_upwards [bounded_disc_map_radial_limits_avoid_boundary_point_ae Q hQ hQbound hQzero hnξ]
    with θ hθ
  intro w hw heq
  subst w
  have hlim := (FunctionTheory.analyticAt_blaschkeFactor_of_norm_le_one ha hξ.le).continuousAt.tendsto.comp hw
  exact hθ (FunctionTheory.blaschkeFactor a ξ) hlim rfl

end MCWDClassification
