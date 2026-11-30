module
public import MCWDClassification.External.WanderingDynamics.MeromorphicDynamics
public import FunctionTheory.Analytic.FiniteOrbitLocalDegree
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set Function
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The Fatou component through z, using the existing local-normality
Fatou set. It is empty when z is not in the Fatou set. -/
def fatouComponent (f : PlaneMeromorphicMap) (z : ℂ) : Set ℂ :=
  connectedComponentIn f.fatouSet z

theorem fatouSet_subset_validOrbitSet (f : PlaneMeromorphicMap) :
    f.fatouSet ⊆ f.validOrbitSet := by
  rintro z ⟨U, _, hz, hU, _⟩
  exact hU hz

/-- Shifting a valid orbit preserves validity; poles are not treated as
ordinary finite values of the normal representative. -/
theorem iterate_mem_validOrbitSet (f : PlaneMeromorphicMap) {z : ℂ}
    (hz : z ∈ f.validOrbitSet) (n : ℕ) :
    (f.representative^[n]) z ∈ f.validOrbitSet := by
  intro k
  rw [← Function.iterate_add_apply]
  exact hz (k + n)

/-- Finite iterates are analytic at every point with a valid orbit. -/
theorem analyticAt_iterate_of_validOrbit (f : PlaneMeromorphicMap) {z : ℂ}
    (hz : z ∈ f.validOrbitSet) (n : ℕ) :
    AnalyticAt ℂ (f.representative^[n]) z :=
  FunctionTheory.analyticAt_iterate_of_finite_orbit (fun k _ => hz k)

theorem fatouComponent_subset_fatouSet (f : PlaneMeromorphicMap) (z : ℂ) :
    f.fatouComponent z ⊆ f.fatouSet := connectedComponentIn_subset _ _

theorem isOpen_fatouComponent (f : PlaneMeromorphicMap) (z : ℂ) :
    IsOpen (f.fatouComponent z) := f.isOpen_fatouSet.connectedComponentIn

theorem isConnected_fatouComponent (f : PlaneMeromorphicMap) {z : ℂ}
    (hz : z ∈ f.fatouSet) : IsConnected (f.fatouComponent z) :=
  isConnected_connectedComponentIn_iff.mpr hz

/-- All finite iterates are genuinely holomorphic on a Fatou component. -/
theorem analyticOnNhd_iterate_fatouComponent (f : PlaneMeromorphicMap)
    (z : ℂ) (n : ℕ) : AnalyticOnNhd ℂ (f.representative^[n]) (f.fatouComponent z) := by
  intro w hw
  exact f.analyticAt_iterate_of_validOrbit
    (f.fatouSet_subset_validOrbitSet (f.fatouComponent_subset_fatouSet z hw)) n

/-- A forward image of a Fatou component is connected. Identifying the
containing forward Fatou component is a separate normality step. -/
theorem isConnected_iterate_image_fatouComponent (f : PlaneMeromorphicMap)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) :
    IsConnected ((f.representative^[n]) '' f.fatouComponent z) :=
  (f.isConnected_fatouComponent hz).image _
    (f.analyticOnNhd_iterate_fatouComponent z n).continuousOn

end WanderingDynamics.PlaneMeromorphicMap
