module
public import MCWDClassification.SphereConnectivityOne
public import MCWDClassification.MeromorphicGlobalBehaviour

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Connectivity one means topological simple connectivity for the actual
forward Fatou component, with the same base point as the dynamics model. -/
theorem wanderingComponent_simplyConnected_of_connectivity_eq_one
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U) (n : ℕ)
    (hc : f.wanderingConnectivity hU n = 1) :
    SimplyConnectedSpace (f.forwardComponent (f.wanderingBasePoint hU : ℂ) n) := by
  let := f.forwardComponent_connectedSpace hU.nonconstant
    (hU.1.subset_fatouSet (f.wanderingBasePoint hU).property) n
  exact MCWDClassification.isSimplyConnected_of_sphereConnectivity_eq_one
    (f.forwardComponent (f.wanderingBasePoint hU : ℂ) n).isOpen
    (isConnected_iff_connectedSpace.mpr inferInstance) hc

/-- Eventual connectivity one supplies the actual forward simple-connectivity
hypothesis, rather than an extra condition on the hyperbolic model. -/
theorem eventually_simplyConnected_of_eventualConnectivity_one
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hc : f.HasEventualConnectivity hU 1) :
    ∀ᶠ n in atTop, SimplyConnectedSpace
      (f.forwardComponent (f.wanderingBasePoint hU : ℂ) n) := by
  obtain ⟨N, hN⟩ := hc
  exact eventually_atTop.mpr ⟨N, fun n hn =>
    f.wanderingComponent_simplyConnected_of_connectivity_eq_one hU n (hN n hn)⟩

/-- The connectivity-one case is essentially thick, as required in the
meromorphic classification. No Riemann-Hurwitz hypothesis is used. -/
theorem wanderingEssentiallyThick_of_eventualConnectivity_one
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hc : f.HasEventualConnectivity hU 1) : f.WanderingEssentiallyThick hU :=
  (f.wanderingEssentiallyThick_iff hU).mpr
    ((f.wanderingModel hU).essentiallyThick_of_eventually_simplyConnected
      (f.eventually_simplyConnected_of_eventualConnectivity_one hU hc))

/-- Eventual connectivity one makes infinitesimal eventual isometry global.
The resulting time threshold works for every noncoalescing pair at once. -/
theorem wanderingGloballyEventuallyIsometric_of_eventualConnectivity_one
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hi : f.WanderingInfinitesimallyEventuallyIsometric hU)
    (hc : f.HasEventualConnectivity hU 1) : f.WanderingGloballyEventuallyIsometric hU :=
  f.wanderingGloballyEventuallyIsometric_of_eventually_simplyConnected hU hi
    (f.eventually_simplyConnected_of_eventualConnectivity_one hU hc)

/-- The semi-contracting branch in the actual eventual-connectivity-one
case has the full strict convergence behaviour on noncoalescing pairs. -/
theorem wanderingGloballySemiContracting_of_eventualConnectivity_one
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hs : f.WanderingInfinitesimallySemiContracting hU)
    (hc : f.HasEventualConnectivity hU 1) : f.WanderingGloballySemiContracting hU :=
  f.wanderingGloballySemiContracting_of_thick hU hs
    (f.wanderingEssentiallyThick_of_eventualConnectivity_one hU hc)

end WanderingDynamics.PlaneMeromorphicMap
