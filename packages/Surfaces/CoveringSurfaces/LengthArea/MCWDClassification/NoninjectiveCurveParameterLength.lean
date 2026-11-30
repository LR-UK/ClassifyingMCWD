module
public import MCWDClassification.RealNoninjectiveParameterJacobian
public import MCWDClassification.SphericalCirclePathLength
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal Manifold
namespace MCWDClassification
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace

/-- The exact speed integral under a possibly MANY-TO-ONE analytic real
reparameterization counts the actual parameter fibres. The parameter
partition and Jacobian equality are derived; repeated traversals are not
collapsed to image-trace length. -/
theorem curve_speed_lintegral_eq_parameter_fibre_count
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hh : AnalyticOnNhd ℝ h S) (hd : ∀ t ∈ S, deriv h t ≠ 0)
    (γ : ℝ → E) (hγ : ∀ t ∈ S, DifferentiableAt ℝ γ (h t)) :
    (∫⁻ t in S, ‖deriv (γ ∘ h) t‖ₑ) =
      ∫⁻ y, ({t ∈ S | h t = y}.encard : ℝ≥0∞) * ‖deriv γ y‖ₑ := by
  have heq := (measurable_fibre_count_and_real_parameter_jacobian hS hh hd).2
    (fun y => ‖deriv γ y‖ₑ) (measurable_deriv γ).enorm
  calc
    (∫⁻ t in S, ‖deriv (γ ∘ h) t‖ₑ) =
        ∫⁻ t in S, ENNReal.ofReal |deriv h t| * ‖deriv γ (h t)‖ₑ := by
      apply setLIntegral_congr_fun hS
      intro t ht
      change ‖deriv (γ ∘ h) t‖ₑ = ENNReal.ofReal |deriv h t| * ‖deriv γ (h t)‖ₑ
      have hchain := (hγ t ht).hasDerivAt.scomp t (hh t ht).differentiableAt.hasDerivAt
      rw [hchain.deriv, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
        ENNReal.ofReal_mul (abs_nonneg _), ofReal_norm]
    _ = _ := heq

/-- The same actual parameter-count formula in the paper's EXISTING unit
sphere stereographic metric, retaining its factor two. Target regularity
is only needed at actual image parameters; no global target parametrization
or target edge partition is assumed. -/
theorem spherical_curve_speed_lintegral_eq_parameter_fibre_count
    {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hh : AnalyticOnNhd ℝ h S) (hd : ∀ t ∈ S, deriv h t ≠ 0)
    (β : ℝ → ℂ) (hβ : ∀ t ∈ S, DifferentiableAt ℝ β (h t)) :
    (∫⁻ t in S, ‖deriv (fun s => NoWanderingDomains.stereoEmbed (β (h s) : OnePoint ℂ)) t‖ₑ) =
      ∫⁻ y, ({t ∈ S | h t = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun y => NoWanderingDomains.stereoEmbed (β y : OnePoint ℂ)
  have hγ : ∀ t ∈ S, DifferentiableAt ℝ γ (h t) := by
    intro t ht
    have hstereo : DifferentiableAt ℝ
        (fun w : ℂ => NoWanderingDomains.stereoEmbed (w : OnePoint ℂ)) (β (h t)) :=
      NoWanderingDomains.differentiableAt_stereoEmbed_comp_coe (differentiableAt_id (𝕜 := ℂ))
    exact hstereo.comp (h t) (hβ t ht)
  have heq := curve_speed_lintegral_eq_parameter_fibre_count hS hh hd γ hγ
  change (∫⁻ t in S, ‖deriv (γ ∘ h) t‖ₑ) = _
  rw [heq]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ h '' S
  · obtain ⟨t, ht, hty⟩ := hy
    have hb : DifferentiableAt ℝ β y := hty ▸ hβ t ht
    rw [← ofReal_norm, norm_deriv_stereoEmbed_coe_curve hb]
  · have hempty : {t ∈ S | h t = y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hy ⟨t, ht.1, ht.2⟩
    simp only [hempty, encard_empty, ENat.toENNReal_zero, zero_mul]

/-- Actual unit-sphere path length of a reparameterized arc equals its
true parameter multiplicity-weighted spherical target speed. This is an
EQUALITY from the one-dimensional Jacobian, not a variation upper bound. -/
theorem pathELength_spherical_reparam_eq_parameter_fibre_count
    {h : ℝ → ℝ} (a b : ℝ)
    (hh : AnalyticOnNhd ℝ h (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, deriv h t ≠ 0)
    (β : ℝ → ℂ) (hβ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ β (h t)) :
    Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t => NoWanderingDomains.stereoEmbed (β (h t) : OnePoint ℂ)) a b =
      ∫⁻ y, ({t ∈ Ioo a b | h t = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  rw [pathELength_eq_lintegral_enorm_deriv]
  exact spherical_curve_speed_lintegral_eq_parameter_fibre_count measurableSet_Ioo hh hd β hβ

end MCWDClassification

