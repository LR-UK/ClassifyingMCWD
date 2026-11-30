module
public import MCWDClassification.MeromorphicRelativeBoundaryLength
public import MCWDClassification.MeromorphicRadialCutExhaustion
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal Manifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual spherical length of a mapped circular sub-arc, using the genuine
meromorphic sphere value and the same NoWanderingDomains unit-sphere metric. -/
theorem pathELength_stereoSphereValue_circle (f : PlaneMeromorphicMap)
    (c : ℂ) (r a b : ℝ)
    (hreg : ∀ t ∈ Ioo a b, circleMap c r t ∈ f.regularSet) :
    Manifold.pathELength 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (fun t => NoWanderingDomains.stereoEmbed
        (FunctionTheory.meromorphicSphereValue f.representative (circleMap c r t))) a b =
      ENNReal.ofReal |r| * ∫⁻ t in Ioo a b, ENNReal.ofReal
        (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
          (circleMap c r t)) := by
  rw [MCWDClassification.pathELength_eq_lintegral_enorm_deriv,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  exact f.enorm_deriv_stereoSphereValue_circle c r t (hreg t ht)

/-- The EXACT radial relative length used by the Bolsch cofinal cuts is
an integral of genuine mapped boundary speed. All source regularity and
measurability are discharged from the actual Fatou and target hypotheses.
The angular restriction retains traversals, rather than image-trace length. -/
theorem forwardComponent_radial_relative_length_eq_actual_spherical_speed
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball c r) a
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    TauCeti.circleLIntegral ((frontier C ∩ W).indicator (U.indicator (fun w => ENNReal.ofReal (δ w)))) c r =
      ∫⁻ t in (circleMap c r ⁻¹' (frontier C ∩ W)) ∩ Ioo (-Real.pi) Real.pi,
        ‖deriv (fun s => NoWanderingDomains.stereoEmbed
          (FunctionTheory.meromorphicSphereValue f.representative (circleMap c r s))) t‖ₑ := by
  let U := (f.forwardComponent z n : Set ℂ)
  have hUreg : U ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  exact f.radial_relative_frontier_spherical_length_eq_restricted_speed U
    (U ∩ f.representative ⁻¹' Ω) (f.forwardComponent_target_preimage_isOpen hz n hΩ)
    inter_subset_left hUreg a c r hr
end WanderingDynamics.PlaneMeromorphicMap
