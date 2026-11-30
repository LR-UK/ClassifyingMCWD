module
public import MCWDClassification.VariationIntegralSpeedBound
public import MCWDClassification.SphericalCurveSpeed
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MCWDClassification
/-- An actual ambient real-analytic complex edge has metric variation at
most its factor-two spherical speed integral, in the original unit-sphere
stereographic normalization. Nonvanishing of the edge derivative is not
needed for this upper bound. -/
theorem analytic_spherical_edge_variation_le_speed_integral
    {β : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hβ : AnalyticOnNhd ℝ β (Icc a b)) :
    eVariationOn (fun t => NoWanderingDomains.stereoEmbed (β t : OnePoint ℂ))
      (Icc a b) ≤
        ∫⁻ t in Ioo a b, ENNReal.ofReal (2 * ‖deriv β t‖ / (1 + ‖β t‖^2)) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      DifferentiableAt ℝ (fun s => NoWanderingDomains.stereoEmbed (β s : OnePoint ℂ)) t :=
    (NoWanderingDomains.differentiableAt_stereoEmbed_comp_coe
      (differentiableAt_id (𝕜 := ℂ))).comp t (hβ t ht).differentiableAt
  have hB : ContinuousOn (fun t => 2 * ‖deriv β t‖ / (1 + ‖β t‖^2)) (Icc a b) :=
    (continuousOn_const.mul hβ.deriv.continuousOn.norm).div
      (continuousOn_const.add (hβ.continuousOn.norm.pow 2)) (fun _ _ => by positivity)
  apply eVariationOn_le_lintegral_of_deriv_bound hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
    (fun t => 2 * ‖deriv β t‖ / (1 + ‖β t‖^2)) (fun _ => by positivity)
  · intro t ht
    exact (norm_deriv_stereoEmbed_coe_curve (hβ t (Ioo_subset_Icc_self ht)).differentiableAt).le
  · exact hB.intervalIntegrable_of_Icc hab

/-- The drawn parameter need only agree with its retained analytic ambient
parameter on the edge interval. In particular, this theorem never
differentiates a clamped drawing. -/
theorem carrier_spherical_edge_variation_le_ambient_speed_integral
    {δ β : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hβ : AnalyticOnNhd ℝ β (Icc a b)) (hsame : EqOn δ β (Icc a b)) :
    eVariationOn (fun t => NoWanderingDomains.stereoEmbed (δ t : OnePoint ℂ))
      (Icc a b) ≤
        ∫⁻ t in Ioo a b, ENNReal.ofReal (2 * ‖deriv β t‖ / (1 + ‖β t‖^2)) := by
  have heq : EqOn (fun t => NoWanderingDomains.stereoEmbed (δ t : OnePoint ℂ))
      (fun t => NoWanderingDomains.stereoEmbed (β t : OnePoint ℂ)) (Icc a b) := by
    intro t ht
    change NoWanderingDomains.stereoEmbed (δ t : OnePoint ℂ) =
      NoWanderingDomains.stereoEmbed (β t : OnePoint ℂ)
    rw [hsame ht]
  rw [eVariationOn.eq_of_eqOn heq]
  exact analytic_spherical_edge_variation_le_speed_integral hab hβ

/-- Subtype-carrier form matching the actual finite physical-edge
subdivision: the carrier may be merely topological, while all speed is
computed on the analytically extending ambient curve. -/
theorem subtype_carrier_spherical_variation_le_ambient_speed_integral
    {S : Set ℂ} {δ : ℝ → S} {β : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hβ : AnalyticOnNhd ℝ β (Icc a b))
    (hsame : ∀ t ∈ Icc a b, β t = (δ t : ℂ)) :
    eVariationOn (fun t => NoWanderingDomains.stereoEmbed ((δ t : ℂ) : OnePoint ℂ))
      (Icc a b) ≤
        ∫⁻ t in Ioo a b, ENNReal.ofReal (2 * ‖deriv β t‖ / (1 + ‖β t‖^2)) :=
  carrier_spherical_edge_variation_le_ambient_speed_integral hab hβ
    (fun _ ht => (hsame _ ht).symm)
end MCWDClassification
