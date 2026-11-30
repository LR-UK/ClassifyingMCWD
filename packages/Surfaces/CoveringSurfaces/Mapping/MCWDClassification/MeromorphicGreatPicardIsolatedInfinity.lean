module
public import MCWDClassification.GreatPicardExteriorTwoValues
public import MCWDClassification.ConnectivityThreeOmittedFiniteValues
public import MCWDClassification.TranscendentalInfinitySingularity
public import MCWDClassification.MeromorphicIsolatedInfinityExterior
@[expose] public section
noncomputable section
open Set Function Metric
open scoped OnePoint
namespace MCWDClassification

/-- Great Picard's WHOLE-exterior specialization with the ACTUAL native
sphere-connectivity hypothesis. Two omitted finite values are derived
from c(V)>=3. Combined with the checked infinity classification, the
original global meromorphic map is rational; no Picard conclusion is an
input and no poles/finite-degree condition is imposed on the whole plane. -/
theorem rational_meromorphic_of_holomorphic_exterior_maps_connectivity_three
    {f : ℂ → ℂ} (hf : MeromorphicOn f univ) {R : ℝ} (hR : 0 < R)
    (hExt : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    {V : Set ℂ} (hthree : 3 ≤ sphereConnectivity V)
    (hm : MapsTo f (closedBall (0 : ℂ) R)ᶜ V) :
    FunctionTheory.IsRationalMeromorphic f := by
  obtain ⟨a,ha,b,hb,hab⟩ := exists_two_distinct_planar_complement_of_connectivity_ge_three hthree
  have hInf := meromorphic_inverse_zero_of_exterior_two_omitted_values f hR hExt hab
    (fun z hz he => ha (he ▸ hm hz)) (fun z hz he => hb (he ▸ hm hz))
  exact rational_meromorphic_of_meromorphic_inverse_zero hf hInf

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The isolated-infinity branch in Bolsch's actual nonproper Fatou proof
is IMPOSSIBLE for the manuscript's nonrational map when the target has
connectivity>=3. Hence infinity actually accumulates the FINITE source
frontier. The exterior, regularity, omitted values, Picard extension and
rational contradiction are all derived. No area/valence/Picard premise. -/
theorem nonproper_transcendental_finite_frontier_accumulates_at_infinity
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (hthree : 3 ≤ MCWDClassification.sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ)) :
    (∞ : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' frontier
      (f.forwardComponent z n : Set ℂ)) := by
  by_contra hIso
  obtain ⟨R,hR,hsub⟩ := f.nonproper_forwardComponent_exterior_of_isolated_infinity hn hz n hnp hIso
  have hUreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hExt : DifferentiableOn ℂ f.representative (closedBall (0 : ℂ) R)ᶜ :=
    (f.analyticOnNhd_regularSet.mono (hsub.trans hUreg)).differentiableOn
  have hm : MapsTo f.representative (closedBall (0 : ℂ) R)ᶜ
      (f.forwardComponent z (n+1) : Set ℂ) := by
    intro w hw
    exact (f.forwardComponentMap hn hz n ⟨w,hsub hw⟩).property
  exact htrans (MCWDClassification.rational_meromorphic_of_holomorphic_exterior_maps_connectivity_three
    f.normal.meromorphicOn hR hExt hthree hm)

end WanderingDynamics.PlaneMeromorphicMap
