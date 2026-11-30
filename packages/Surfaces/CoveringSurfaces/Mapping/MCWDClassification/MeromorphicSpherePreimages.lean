module
public import MCWDClassification.MeromorphicFatouPreimages
public import ComplexApproximation.Topology.Nonseparation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The genuine sphere-valued meromorphic map enters a finite plane set
exactly at its regular preimage. Internal normal values at poles never
enter that finite target. -/
theorem sphereValue_mem_finite_image_iff (f : PlaneMeromorphicMap)
    (V : Set ℂ) (z : ℂ) :
    FunctionTheory.meromorphicSphereValue f.representative z ∈
      ((↑) : ℂ → OnePoint ℂ) '' V ↔ z ∈ f.regularPreimage V := by
  by_cases hz : AnalyticAt ℂ f.representative z
  · rw [FunctionTheory.meromorphicSphereValue_of_analytic hz]
    constructor
    · rintro ⟨w, hw, heq⟩
      refine ⟨hz, ?_⟩
      change f.representative z ∈ V
      exact OnePoint.coe_injective heq ▸ hw
    · intro h
      exact ⟨f.representative z, h.2, rfl⟩
  · rw [FunctionTheory.meromorphicSphereValue_of_not_analytic hz]
    constructor
    · rintro ⟨w, _, heq⟩
      exact False.elim (OnePoint.coe_ne_infty w heq)
    · intro h
      exact False.elim (hz h.1)

/-- Bolsch's boundary condition (2.1) at finite source points: the actual
meromorphic sphere value at the frontier of a preimage component lies on
the spherical frontier of the target. No properness is assumed. -/
theorem preimageComponent_frontier_sphereValue
    (f : PlaneMeromorphicMap) {V : Set ℂ} (hV : IsOpen V)
    {a : ℂ} (ha : a ∈ f.regularPreimage V) :
    MapsTo (FunctionTheory.meromorphicSphereValue f.representative)
      (frontier (connectedComponentIn (f.regularPreimage V) a))
      (frontier (((↑) : ℂ → OnePoint ℂ) '' V)) := by
  let A := connectedComponentIn (f.regularPreimage V) a
  let F := FunctionTheory.meromorphicSphereValue f.representative
  have hm : MapsTo F A (((↑) : ℂ → OnePoint ℂ) '' V) := by
    intro x hx
    exact (f.sphereValue_mem_finite_image_iff V x).mpr
      (connectedComponentIn_subset _ _ hx)
  have hcl : MapsTo F (closure A) (closure (((↑) : ℂ → OnePoint ℂ) '' V)) :=
    hm.closure_of_continuousOn (FunctionTheory.continuous_meromorphicSphereValue f.normal).continuousOn
  have hVo : IsOpen (((↑) : ℂ → OnePoint ℂ) '' V) := OnePoint.isOpen_image_coe.mpr hV
  intro b hb
  refine ⟨hcl (frontier_subset_closure hb), ?_⟩
  rw [hVo.interior_eq]
  intro hbV
  exact ComplexApproximation.frontier_component_subset_compl (f.isOpen_regularPreimage hV)
    ha hb ((f.sphereValue_mem_finite_image_iff V b).mp hbV)

/-- The same finite-boundary condition for ACTUAL successive Fatou
components, using their checked component-of-regular-preimage identity. -/
theorem forwardComponent_frontier_sphereValue (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet)
    (n : ℕ) :
    MapsTo (FunctionTheory.meromorphicSphereValue f.representative)
      (frontier (f.forwardComponent z n : Set ℂ))
      (frontier (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z (n + 1) : Set ℂ))) := by
  have ha : (f.representative^[n]) z ∈ f.regularPreimage (f.forwardComponent z (n + 1)) := by
    refine ⟨f.iterate_mem_validOrbitSet (f.fatouSet_subset_validOrbitSet hz) n 0, ?_⟩
    change f.representative ((f.representative^[n]) z) ∈
      f.fatouComponent ((f.representative^[n + 1]) z)
    simpa only [fatouComponent, Function.iterate_succ_apply'] using
      (mem_connectedComponentIn (f.iterate_mem_fatouSet hn hz (n + 1)))
  rw [f.forwardComponent_eq_regularPreimageComponent hn hz n]
  exact f.preimageComponent_frontier_sphereValue (f.forwardComponent z (n + 1)).isOpen ha

end WanderingDynamics.PlaneMeromorphicMap
