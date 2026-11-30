module
public import MCWDClassification.MeromorphicSphericalCircleLength
public import MCWDClassification.SphericalCirclePathLength
public import MCWDClassification.MeromorphicComponentHolomorphic
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal Manifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Actual spherical path length of a regular parametrized source arc. This
is a speed integral along the map, retaining every traversal of its image. -/
theorem pathELength_stereoSphereValue_curve (f : PlaneMeromorphicMap)
    (γ : ℝ → ℂ) (a b : ℝ)
    (hγ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hreg : ∀ t ∈ Ioo a b, γ t ∈ f.regularSet) :
    Manifold.pathELength 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (fun t => NoWanderingDomains.stereoEmbed
        (FunctionTheory.meromorphicSphereValue f.representative (γ t))) a b =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) (γ t)) * ‖deriv γ t‖ₑ := by
  rw [MCWDClassification.pathELength_eq_lintegral_enorm_deriv]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [← ofReal_norm,f.norm_deriv_stereoSphereValue_curve (hγ t ht) (hreg t ht)]
  rw [ENNReal.ofReal_mul (by rw [f.sphericalDeriv_sphereValue_eq (hreg t ht)]; positivity),ofReal_norm]

/-- The real relative length of a circle-cut component is exactly the
angular integral of the actual mapped unit-sphere speed over its relative
frontier, rather than a larger cutting circle or an image-set measure. -/
theorem radial_relative_frontier_spherical_length_eq_actual_speed
    (f : PlaneMeromorphicMap) (U W : Set ℂ) (hWU : W ⊆ U)
    (hUreg : U ⊆ f.regularSet) (a c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (W ∩ ball c r) a) ∩ W).indicator
        (U.indicator (fun z => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)))) c r =
      ∫⁻ t in Ioo (-Real.pi) Real.pi,
        (circleMap c r ⁻¹' (frontier (connectedComponentIn (W ∩ ball c r) a) ∩ W)).indicator
        (fun t => ‖deriv (fun s => NoWanderingDomains.stereoEmbed
          (FunctionTheory.meromorphicSphereValue f.representative (circleMap c r s))) t‖ₑ) t := by
  classical
  have hind : (frontier (connectedComponentIn (W ∩ ball c r) a) ∩ W).indicator
      (U.indicator (fun z => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z))) =
      (frontier (connectedComponentIn (W ∩ ball c r) a) ∩ W).indicator
        (fun z => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)) := by
    funext z
    by_cases hz : z ∈ frontier (connectedComponentIn (W ∩ ball c r) a) ∩ W
    · simp only [indicator_of_mem hz,indicator_of_mem (hWU hz.2)]
    · simp only [indicator_of_notMem hz]
  rw [hind]
  exact f.circleLIntegral_spherical_density_eq_stereoSphereValue_speed _
    (fun _ hx => hUreg (hWU hx.2)) c r hr

/-- Measurable relative-frontier version: this is the restricted angular
speed integral of the genuine mapped boundary curve, with multiplicity. -/
theorem radial_relative_frontier_spherical_length_eq_restricted_speed
    (f : PlaneMeromorphicMap) (U W : Set ℂ) (hW : IsOpen W) (hWU : W ⊆ U)
    (hUreg : U ⊆ f.regularSet) (a c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (W ∩ ball c r) a) ∩ W).indicator
        (U.indicator (fun z => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)))) c r =
      ∫⁻ t in (circleMap c r ⁻¹' (frontier (connectedComponentIn (W ∩ ball c r) a) ∩ W)) ∩
        Ioo (-Real.pi) Real.pi,
        ‖deriv (fun s => NoWanderingDomains.stereoEmbed
          (FunctionTheory.meromorphicSphereValue f.representative (circleMap c r s))) t‖ₑ := by
  rw [f.radial_relative_frontier_spherical_length_eq_actual_speed U W hWU hUreg a c r hr]
  exact setLIntegral_indicator
    ((isClosed_frontier.measurableSet.inter hW.measurableSet).preimage (continuous_circleMap c r).measurable) _
end WanderingDynamics.PlaneMeromorphicMap

