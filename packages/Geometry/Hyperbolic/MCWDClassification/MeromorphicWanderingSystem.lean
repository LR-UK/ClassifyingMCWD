module
public import MCWDClassification.MeromorphicComponentHolomorphic
public import MCWDClassification.PlaneDomainHyperbolicity
public import MCWDClassification.Systems

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Hyperbolicity of the actual forward wandering components follows from
uniformisation and the two omitted orbit points, not from an adapter field. -/
theorem forwardComponent_hyperbolic (f : PlaneMeromorphicMap)
    {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    RiemannDynamics.IsHyperbolic (f.forwardComponent z n) := by
  let := f.forwardComponent_connectedSpace hn (hU.1.subset_fatouSet hz) n
  obtain ⟨a, b, hab, ha, hb⟩ := hU.forward_component_omits_two hn hz n
  exact MCWDClassification.isHyperbolic_planeDomain_of_two_omitted
    (f.forwardComponent z n) hab ha hb

/-- The non-autonomous system induced by the meromorphic wandering domain.
All geometric and holomorphic fields are proved for its actual component maps. -/
def wanderingSystem (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ U) : MCWDClassification.HyperbolicSystem where
  U n := f.forwardComponent z n
  connected n := f.forwardComponent_connectedSpace hn (hU.1.subset_fatouSet hz) n
  hyperbolic n := f.forwardComponent_hyperbolic hU hn hz n
  map := f.forwardComponentMap hn (hU.1.subset_fatouSet hz)
  holomorphic := f.forwardComponentMap_holomorphic hn (hU.1.subset_fatouSet hz)
  nonconstant := f.forwardComponentMap_nonconstant hn (hU.1.subset_fatouSet hz)

/-- The initial component in the constructed system is the given domain. -/
theorem forwardComponent_zero_eq (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) {z : ℂ} (hz : z ∈ U) :
    (f.forwardComponent z 0 : Set ℂ) = U := by
  obtain ⟨a, _, rfl⟩ := hU.1
  exact (connectedComponentIn_eq hz).symm

/-- The system orbit is the actual meromorphic iterate, after taking its
plane value. This bridge is used to transfer the paper's system theorems. -/
theorem wanderingSystem_orbit_coe (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ U) (w : (f.wanderingSystem hU hn hz).U 0) (n : ℕ) :
    (Subtype.val ((f.wanderingSystem hU hn hz).orbit w n)) = (f.representative^[n]) (Subtype.val w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f.representative (Subtype.val ((f.wanderingSystem hU hn hz).orbit w n)) =
      (f.representative^[n + 1]) (Subtype.val w)
    rw [Function.iterate_succ_apply', ih]

end WanderingDynamics.PlaneMeromorphicMap
