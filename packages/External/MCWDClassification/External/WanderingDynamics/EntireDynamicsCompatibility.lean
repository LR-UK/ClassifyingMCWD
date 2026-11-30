module
/- Retained complete source from WanderingDynamics (local source snapshot), Apache-2.0.
Only module exposure/import paths and Lean compatibility adapted here.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import MCWDClassification.External.WanderingDynamics.MeromorphicDynamics
public import FunctionTheory.Meromorphic.RationalInfinity

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open Set Filter

namespace WanderingDynamics.PlaneMeromorphicMap

set_option autoImplicit false

/-- Every plane point has a valid orbit for an entire representative. -/
theorem validOrbitSet_eq_univ_of_entire (G : PlaneMeromorphicMap)
    (hG : AnalyticOnNhd ℂ G.representative univ) :
    G.validOrbitSet = univ := by
  apply eq_univ_of_forall
  intro z n
  exact hG ((G.representative^[n]) z) (mem_univ _)

/-- The meromorphic and entire escaping-set definitions agree. -/
theorem escapingSet_eq_of_entire (G : PlaneMeromorphicMap)
    (hG : AnalyticOnNhd ℂ G.representative univ) :
    G.escapingSet = ComplexDynamics.escapingSet G.representative := by
  rw [escapingSet, G.validOrbitSet_eq_univ_of_entire hG, univ_inter]

/-- On entire maps the normality definitions are literally the same once
the vacuous regular-orbit condition is removed. -/
theorem fatouSet_eq_of_entire (G : PlaneMeromorphicMap)
    (hG : AnalyticOnNhd ℂ G.representative univ) :
    G.fatouSet = ComplexDynamics.fatouSet G.representative := by
  ext z
  constructor
  · rintro ⟨U, hU, hz, _, hnormal⟩
    exact ⟨U, hU, hz, hnormal⟩
  · rintro ⟨U, hU, hz, hnormal⟩
    refine ⟨U, hU, hz, ?_, hnormal⟩
    rw [G.validOrbitSet_eq_univ_of_entire hG]
    exact subset_univ _

theorem juliaSet_eq_of_entire (G : PlaneMeromorphicMap)
    (hG : AnalyticOnNhd ℂ G.representative univ) :
    G.juliaSet = ComplexDynamics.juliaSet G.representative := by
  rw [juliaSet, ComplexDynamics.juliaSet, G.fatouSet_eq_of_entire hG]

/-- Nonrational entire representatives satisfy the existing public
ComplexDynamics definition of a transcendental entire function. -/
theorem isTranscendentalEntire_of_not_rational (G : PlaneMeromorphicMap)
    (hG : AnalyticOnNhd ℂ G.representative univ)
    (hnr : ¬ FunctionTheory.IsRationalMeromorphic G.representative) :
    ComplexDynamics.IsTranscendentalEntire G.representative := by
  refine ⟨fun z => (hG z (mem_univ z)).differentiableAt, ?_⟩
  rintro ⟨p, hp⟩
  apply hnr
  refine ⟨p, 1, one_ne_zero, fun a => Filter.Eventually.of_forall ?_⟩
  intro z
  simpa only [Polynomial.eval_one, div_one] using hp z

end WanderingDynamics.PlaneMeromorphicMap
