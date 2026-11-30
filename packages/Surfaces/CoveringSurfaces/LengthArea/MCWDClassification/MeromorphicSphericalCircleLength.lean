module
public import MCWDClassification.SphericalCurveSpeed
public import TauCeti.MeasureTheory.Integral.CircleLIntegral
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The speed of the GENUINE meromorphic sphere value along a regular
source curve equals the pullback spherical density times source speed. -/
theorem norm_deriv_stereoSphereValue_curve (f : PlaneMeromorphicMap)
    {γ : ℝ → ℂ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (ht : γ t ∈ f.regularSet) :
    ‖deriv (fun s => NoWanderingDomains.stereoEmbed
      (FunctionTheory.meromorphicSphereValue f.representative (γ s))) t‖ =
      NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) (γ t) * ‖deriv γ t‖ := by
  have heq : (fun s => NoWanderingDomains.stereoEmbed
      (FunctionTheory.meromorphicSphereValue f.representative (γ s))) =ᶠ[𝓝 t]
      fun s => NoWanderingDomains.stereoEmbed (f.representative (γ s) : OnePoint ℂ) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (f.isOpen_regularSet.mem_nhds ht)] with s hs
    rw [FunctionTheory.meromorphicSphereValue_of_analytic hs]
  rw [heq.deriv_eq,MCWDClassification.norm_deriv_stereoEmbed_holomorphic_curve ht.differentiableAt hγ,
    f.sphericalDeriv_sphereValue_eq ht]

/-- The actual mapped circle has spherical speed r times the SAME
NoWanderingDomains spherical derivative, with the unit-sphere factor two. -/
theorem enorm_deriv_stereoSphereValue_circle (f : PlaneMeromorphicMap)
    (c : ℂ) (r t : ℝ) (ht : circleMap c r t ∈ f.regularSet) :
    ‖deriv (fun s => NoWanderingDomains.stereoEmbed
      (FunctionTheory.meromorphicSphereValue f.representative (circleMap c r s))) t‖ₑ =
      ENNReal.ofReal |r| * ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) (circleMap c r t)) := by
  rw [← ofReal_norm,f.norm_deriv_stereoSphereValue_curve (hasDerivAt_circleMap c r t).differentiableAt ht,
    (hasDerivAt_circleMap c r t).deriv,norm_mul,norm_circleMap_zero,Complex.norm_I,mul_one,mul_comm,
    ENNReal.ofReal_mul (abs_nonneg r)]

/-- Exact angular speed reading of the circular spherical-density integral
on an arbitrary regular carrier S. The actual mapped curve may overlap
itself: its parametrized multiplicity is retained. No image-measure or
length identity is an input. -/
theorem circleLIntegral_spherical_density_eq_stereoSphereValue_speed (f : PlaneMeromorphicMap)
    (S : Set ℂ) (hS : S ⊆ f.regularSet) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    TauCeti.circleLIntegral (S.indicator (fun z => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) z))) c r =
      ∫⁻ t in Ioo (-Real.pi) Real.pi, (circleMap c r ⁻¹' S).indicator
        (fun t => ‖deriv (fun s => NoWanderingDomains.stereoEmbed
          (FunctionTheory.meromorphicSphereValue f.representative (circleMap c r s))) t‖ₑ) t := by
  classical
  rw [TauCeti.circleLIntegral_def,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  by_cases ht : circleMap c r t ∈ S
  · simp only [indicator_apply,mem_preimage,ht,ite_true]
    rw [f.enorm_deriv_stereoSphereValue_circle c r t (hS ht),abs_of_nonneg hr]
  · simp only [indicator_apply,mem_preimage,ht,ite_false,mul_zero]
end WanderingDynamics.PlaneMeromorphicMap


