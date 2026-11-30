module
public import MCWDClassification.MeromorphicSphericalCircleLength
public import MCWDClassification.SphericalCompactTargetSeparation
public import MCWDClassification.VariationIntegralSpeedBound

@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- The actual spherical displacement along ANY original-angular circular
arc, whose initial half-open part is in a regular source, is bounded by the
ORIGINAL full supported circleL. The endpoint may be on the source frontier
or a pole. Truncation, FTC and global normal sphere continuity discharge the
endpoint limit; neither boundary regularity nor a length identity is input. -/
theorem circle_arc_spherical_displacement_le_supported_circleL
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hUreg : (U : Set ℂ) ⊆ f.regularSet) {R a b : ℝ}
    (hR : 0 < R) (hab : a < b) (hb : b ≤ a + 2*Real.pi)
    (hinside : ∀ t ∈ Ico a b, circleMap 0 R t ∈ (U : Set ℂ)) :
    edist (NoWanderingDomains.stereoEmbed
      (FunctionTheory.meromorphicSphereValue f.representative (circleMap 0 R a)))
      (NoWanderingDomains.stereoEmbed
        (FunctionTheory.meromorphicSphereValue f.representative (circleMap 0 R b))) ≤
      TauCeti.circleLIntegral ((U : Set ℂ).indicator (fun w => ENNReal.ofReal
        (NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) w))) 0 R := by
  let F := FunctionTheory.meromorphicSphereValue f.representative
  let S := fun t : ℝ => NoWanderingDomains.stereoEmbed (F (circleMap 0 R t))
  let δ := NoWanderingDomains.sphericalDeriv F
  let ρ := (U : Set ℂ).indicator (fun w => ENNReal.ofReal (δ w))
  have hS : Continuous S := continuous_unitSphere_stereoEmbed.comp
    ((FunctionTheory.continuous_meromorphicSphereValue f.normal).comp (continuous_circleMap 0 R))
  have hδ : ContinuousOn δ (U : Set ℂ) := f.continuousOn_sphericalDeriv_regular_open U hUreg
  have hshort : ∀ t ∈ Ioo a b, edist (S a) (S t) ≤ TauCeti.circleLIntegral ρ 0 R := by
    intro t ht
    have hmap : MapsTo (circleMap 0 R) (Icc a t) (U : Set ℂ) := fun θ hθ =>
      hinside θ ⟨hθ.1,hθ.2.trans_lt ht.2⟩
    have hnorm : ∀ θ ∈ Icc a t, ‖deriv S θ‖ = R * δ (circleMap 0 R θ) := by
      intro θ hθ
      have hh := f.norm_deriv_stereoSphereValue_curve
        (hasDerivAt_circleMap 0 R θ).differentiableAt (hUreg (hmap hθ))
      simpa only [(hasDerivAt_circleMap 0 R θ).deriv,norm_mul,norm_circleMap_zero,
        Complex.norm_I,mul_one,abs_of_pos hR,mul_comm] using hh
    have hB : ContinuousOn (fun θ => ‖deriv S θ‖) (Icc a t) := by
      have htarget : ContinuousOn (fun θ => R * δ (circleMap 0 R θ)) (Icc a t) :=
        continuousOn_const.mul (hδ.comp (continuous_circleMap 0 R).continuousOn hmap)
      exact htarget.congr (fun θ hθ => hnorm θ hθ)
    have hd : DifferentiableOn ℝ S (Ioo a t) := by
      intro θ hθ
      exact (((f.sphereHolomorphicOn_regular_open U hUreg).differentiableAt_stereoEmbed
        (hmap (Ioo_subset_Icc_self hθ))).comp θ
        (hasDerivAt_circleMap 0 R θ).differentiableAt).differentiableWithinAt
    have hvar := eVariationOn_le_lintegral_of_deriv_bound ht.1.le hS.continuousOn hd
      (fun θ => ‖deriv S θ‖) (fun _ => norm_nonneg _) (fun _ _ => le_rfl)
      (hB.intervalIntegrable_of_Icc ht.1.le)
    have hdis := eVariationOn.edist_le S (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le)
    apply hdis.trans (hvar.trans ?_)
    rw [TauCeti.circleLIntegral_eq_lintegral_Ioc ρ 0 R a,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have heq : (∫⁻ θ in Ioo a t, ENNReal.ofReal ‖deriv S θ‖) =
        ∫⁻ θ in Ioo a t, ENNReal.ofReal R * ρ (circleMap 0 R θ) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      have hθU := hmap (Ioo_subset_Icc_self hθ)
      change ENNReal.ofReal ‖deriv S θ‖ = ENNReal.ofReal R *
        (U : Set ℂ).indicator (fun w => ENNReal.ofReal (δ w)) (circleMap 0 R θ)
      rw [indicator_of_mem hθU,hnorm θ (Ioo_subset_Icc_self hθ),ENNReal.ofReal_mul hR.le]
    rw [heq]
    apply lintegral_mono_set
    exact fun θ hθ => ⟨hθ.1,hθ.2.le.trans (ht.2.le.trans hb)⟩
  have hlim : Tendsto (fun t => edist (S a) (S t)) (𝓝[<] b) (𝓝 (edist (S a) (S b))) :=
    (continuous_const.edist hS).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  have hleft : ∀ᶠ t : ℝ in 𝓝[<] b, t < b := self_mem_nhdsWithin
  have habove : ∀ᶠ t : ℝ in 𝓝[<] b, a < t :=
    (eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds
  filter_upwards [hleft,habove] with t htb hat
  exact hshort t ⟨hat,htb⟩

end WanderingDynamics.PlaneMeromorphicMap
