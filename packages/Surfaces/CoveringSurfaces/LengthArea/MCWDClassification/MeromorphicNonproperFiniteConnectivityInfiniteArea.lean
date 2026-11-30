module
public import MCWDClassification.MeromorphicUniformCircleLengthLowerBound
public import MCWDClassification.CircleLIntegralLargeRadiusSelection

@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- The REQUIRED actual finite-source-connectivity Bolsch infinite-area
input, by the published Noshiro circular length--area mechanism. The
infinitely-many-components versus fixed unbounded-component split, large
complementary points, original circular exit arcs, positive spherical chord
and original circleL lower bound are ALL derived. Finite square area would
also supply arbitrarily small large-circleL by the reused annular estimate,
contradicting that bound. No valence/cluster openness/area conclusion is an
assumed classical premise. -/
theorem nonproper_transcendental_finite_connectivity_spherical_area_eq_top
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (hfinite : sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    (hthree : 3 ≤ sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ)) :
    (∫⁻ x in (f.forwardComponent z n : Set ℂ), ENNReal.ofReal
      ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) x)^2)) = ⊤ := by
  by_contra harea
  let U := f.forwardComponent z n
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := (U : Set ℂ).indicator (fun w => ENNReal.ofReal (δ w))
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := fun x hx => f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0
  have hρm : Measurable ρ := f.measurable_regular_spherical_length_density U hUreg
  have hsq : (∫⁻ x, ρ x ^ 2) = ∫⁻ x in (U : Set ℂ), ENNReal.ofReal (δ x ^ 2) := by
    rw [←lintegral_indicator U.isOpen.measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ (U : Set ℂ)
    · have hδpos : 0 ≤ δ x := by
        change 0 ≤ NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) x
        rw [f.sphericalDeriv_sphereValue_eq (hUreg hx)]
        positivity
      change ((U : Set ℂ).indicator (fun w => ENNReal.ofReal (δ w)) x)^2 =
        (U : Set ℂ).indicator (fun w => ENNReal.ofReal (δ w ^ 2)) x
      rw [indicator_of_mem hx,indicator_of_mem hx,ENNReal.ofReal_pow hδpos]
    · simp only [ρ,indicator_of_notMem hx,zero_pow (by decide : 2 ≠ 0)]
  have hsqfin : (∫⁻ x, ρ x ^ 2) ≠ ⊤ := by rw [hsq]; exact harea
  obtain ⟨c,hc,R₀,hLower⟩ :=
    f.nonproper_finite_connectivity_finite_area_circleL_lower_bound hn htrans hz n hnp hfinite hthree harea
  obtain ⟨R,hR,_,hSmall⟩ := exists_large_circleLIntegral_lt_of_lintegral_sq_ne_top hρm 0 hsqfin hc R₀
  exact lt_asymm (hLower R hR) hSmall

end WanderingDynamics.PlaneMeromorphicMap
