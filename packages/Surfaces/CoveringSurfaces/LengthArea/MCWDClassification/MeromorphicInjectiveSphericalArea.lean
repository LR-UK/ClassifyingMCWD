module
public import MCWDClassification.MeromorphicSphericalDensity
public import MCWDClassification.HolomorphicRegularInjectiveCover
public import TauCeti.Analysis.Complex.Conformal.Area
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Pointwise normalization of the ACTUAL meromorphic spherical Jacobian.
The target weight4/(1+|w|^2)^2 agrees with the fixed unit-sphere derivative. -/
theorem spherical_jacobian_density_eq (f : PlaneMeromorphicMap)
    {z : ℂ} (hz : z ∈ f.regularSet) :
    ‖deriv f.representative z‖ₑ ^ 2 * ENNReal.ofReal (4 / (1+‖f.representative z‖^2)^2) =
      ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z)^2) := by
  rw [f.sphericalDeriv_sphereValue_eq hz,←ofReal_norm,
    ←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [div_pow,mul_pow]
  ring

/-- Exact unit-sphere weighted area transport on any measurable injective
piece of the ACTUAL regular meromorphic source. This is a one-sheet
formula, not a noninjective multiplicity assertion. -/
theorem spherical_area_image_eq_of_injOn_regular
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hinj : InjOn f.representative S) :
    (∫⁻ w in f.representative '' S, ENNReal.ofReal (4 / (1+‖w‖^2)^2)) =
      ∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z)^2) := by
  have hd : DifferentiableOn ℂ f.representative U :=
    (f.analyticOnNhd_regularSet.mono hU).differentiableOn
  rw [TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul U.isOpen hd hS hSU hinj]
  exact setLIntegral_congr_fun hS (fun z hz => f.spherical_jacobian_density_eq (hU (hSU hz)))

/-- Arbitrary-weight one-sheet spherical area transport on an ACTUAL
injective measurable source piece. This is the local identity to sum over
a disjoint inverse-piece partition; no multiplicity formula is assumed. -/
theorem spherical_lintegral_image_eq_of_injOn_regular
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hinj : InjOn f.representative S) (g : ℂ → ℝ≥0∞) :
    (∫⁻ w in f.representative '' S, ENNReal.ofReal (4 / (1+‖w‖^2)^2) * g w) =
      ∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z) := by
  have hd : DifferentiableOn ℂ f.representative U :=
    (f.analyticOnNhd_regularSet.mono hU).differentiableOn
  rw [TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul U.isOpen hd hS hSU hinj]
  apply setLIntegral_congr_fun hS
  intro z hz
  change ‖deriv f.representative z‖ₑ ^ 2 *
      (ENNReal.ofReal (4 / (1+‖f.representative z‖^2)^2) * g (f.representative z)) = _
  rw [←mul_assoc,f.spherical_jacobian_density_eq (hU (hSU hz))]

/-- The noncritical part of the ACTUAL open regular source is covered by
countably many actual open injective pieces. This discharges the local
injective-atlas selection needed before multiplicity-area summation. -/
theorem exists_countable_injective_regular_source_cover
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet) :
    ∃ Q : Set (TopologicalSpace.Opens ℂ), Q.Countable ∧
      (⋃ q ∈ Q, (q : Set ℂ)) = {z ∈ (U : Set ℂ) | deriv f.representative z ≠ 0} ∧
      ∀ q ∈ Q, InjOn f.representative q := by
  exact MCWDClassification.exists_countable_injective_open_cover_of_holomorphic_regular_set
    U.isOpen (f.analyticOnNhd_regularSet.mono hU).differentiableOn
end WanderingDynamics.PlaneMeromorphicMap