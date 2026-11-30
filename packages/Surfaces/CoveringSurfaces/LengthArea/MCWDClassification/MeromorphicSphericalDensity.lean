module
public import MCWDClassification.MeromorphicSpherePreimages
public import NoWanderingDomains.NormalFamilies.Zalcman
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Reuse the existing sphere-holomorphic predicate for the GENUINE sphere
value on an open regular source. No new sphere model or pole values are
introduced. -/
theorem sphereHolomorphicOn_regular_open (f : PlaneMeromorphicMap)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet) :
    NoWanderingDomains.SphereHolomorphicOn
      (FunctionTheory.meromorphicSphereValue f.representative) U := by
  have hd : DifferentiableOn ℂ f.representative U :=
    (f.analyticOnNhd_regularSet.mono hU).differentiableOn
  apply (NoWanderingDomains.DifferentiableOn.sphereHolomorphicOn hd U.isOpen).congr
  intro x hx
  exact (FunctionTheory.meromorphicSphereValue_of_analytic (hU hx)).symm

/-- The unit-sphere metric normalization of the ACTUAL meromorphic sphere
value. The factor2 is explicit so later length/area adapters cannot silently
change normalizations. -/
theorem sphericalDeriv_sphereValue_eq (f : PlaneMeromorphicMap)
    {z : ℂ} (hz : z ∈ f.regularSet) :
    NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z =
        2 * ‖deriv f.representative z‖ / (1 + ‖f.representative z‖ ^ 2) := by
  apply NoWanderingDomains.sphericalDeriv_eq_of_eventuallyEq_coe
  · filter_upwards [f.isOpen_regularSet.mem_nhds hz] with w hw
    exact FunctionTheory.meromorphicSphereValue_of_analytic hw
  · exact hz.differentiableAt

/-- Continuous spherical derivative on the actual open holomorphic source,
using the ALREADY CHECKED full Zalcman module, not a new retained port. -/
theorem continuousOn_sphericalDeriv_regular_open (f : PlaneMeromorphicMap)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet) :
    ContinuousOn (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative)) U :=
  (f.sphereHolomorphicOn_regular_open U hU).continuousOn_sphericalDeriv

/-- The actual zero-extended nonnegative spherical length density is
measurable on the plane, even when the holomorphic source has a boundary.
This is the input required by the existing arbitrary-weight polar API. -/
theorem measurable_regular_spherical_length_density (f : PlaneMeromorphicMap)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet) :
    Measurable ((U : Set ℂ).indicator (fun z => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z))) := by
  classical
  have hc : ContinuousOn (fun z => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn (f.continuousOn_sphericalDeriv_regular_open U hU)
  exact hc.measurable_piecewise continuous_const.continuousOn U.isOpen.measurableSet

/-- Squared actual spherical derivative is integrable on each compact
subset of the regular source. This is local finite area, not a claim that
the full possibly nonproper source has finite total spherical area. -/
theorem integrableOn_sphericalDeriv_sq_compact_regular (f : PlaneMeromorphicMap)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun z => (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z) ^ 2) K := by
  apply ContinuousOn.integrableOn_compact hK
  exact ((f.continuousOn_sphericalDeriv_regular_open U hU).mono hKU).pow 2

end WanderingDynamics.PlaneMeromorphicMap
