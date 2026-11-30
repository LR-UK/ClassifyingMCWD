module
public import MCWDClassification.MeromorphicFiniteAreaUnboundedBallComponent
public import MCWDClassification.FiniteSphereConnectivityComplementCircles
public import MCWDClassification.CircleArcToOpenSetFrontier
public import MCWDClassification.SphericalCompactTargetSeparation
public import MCWDClassification.MeromorphicGreatPicardIsolatedInfinity

@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology OnePoint ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Actual uniformly separated circular exit arcs in Noshiro's finite-area
reductio. ALL topology/marked components and the positive spherical constant
are derived from the actual map, finite source connectivity and target>=3.
Original angular circle parameters are retained for the subsequent actual
circleL lower-bound calculation, which is not assumed here. -/
theorem nonproper_finite_connectivity_finite_area_uniform_circular_exit_arcs
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (hfinite : sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    (hthree : 3 ≤ sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ))
    (harea : (∫⁻ x in (f.forwardComponent z n : Set ℂ), ENNReal.ofReal
      ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) x)^2)) ≠ (⊤ : ENNReal)) :
    ∃ η : NNReal, 0 < η ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R → 0 < R ∧
      ∃ a b : ℝ, a < b ∧ b ≤ a + 2*Real.pi ∧
        circleMap 0 R b ∈ frontier (f.forwardComponent z n : Set ℂ) ∧
        (∀ t ∈ Ico a b, circleMap 0 R t ∈ (f.forwardComponent z n : Set ℂ)) ∧
        (η : ENNReal) < edist
          (NoWanderingDomains.stereoEmbed (FunctionTheory.meromorphicSphereValue f.representative (circleMap 0 R a)))
          (NoWanderingDomains.stereoEmbed (FunctionTheory.meromorphicSphereValue f.representative (circleMap 0 R b))) := by
  obtain ⟨b,hb,r,hr,hball,hmargin,a,ha,hunbounded,hcircles⟩ :=
    f.nonproper_forwardComponent_finite_area_unbounded_ball_component hn hz n hnp harea
  have hInf := f.nonproper_transcendental_finite_frontier_accumulates_at_infinity hn htrans hz n hnp hthree
  obtain ⟨Rq,hqcircles⟩ := finite_sphereConnectivity_complement_meets_all_large_circles
    (f.forwardComponent z n).isOpen hfinite hInf
  have hKsub : closedBall b r ⊆ (f.forwardComponent z (n+1) : Set ℂ) :=
    (closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans hmargin
  obtain ⟨η,hη,hsep⟩ := compact_target_spherical_frontier_separation
    (f.forwardComponent z (n+1)).isOpen (isCompact_closedBall b r) hKsub
  refine ⟨η,hη,max ‖a‖ Rq,fun R hR => ?_⟩
  have haR : ‖a‖ < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg a) haR
  obtain ⟨x,hxComp,hxR,hfx⟩ := hcircles R haR.le
  have hxU := f.ball_preimage_component_subset_forwardComponent hn hz n hball ha.1 hxComp
  obtain ⟨q,hqU,hqR⟩ := hqcircles R (lt_of_le_of_lt (le_max_right _ _) hR)
  obtain ⟨α,β,hαβ,hβ,heqx,hfront,hinside⟩ := exists_circle_arc_to_open_set_frontier
    (f.forwardComponent z n).isOpen hRpos hxU hxR hqU hqR
  refine ⟨hRpos,α,β,hαβ,hβ,hfront,hinside,?_⟩
  have hxReg : AnalyticAt ℂ f.representative x := f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hxU) 0
  rw [heqx,FunctionTheory.meromorphicSphereValue_of_analytic hxReg]
  exact hsep (f.representative x) (ball_subset_closedBall hfx) _
    (f.forwardComponent_frontier_sphereValue hn hz n hfront)

end WanderingDynamics.PlaneMeromorphicMap
