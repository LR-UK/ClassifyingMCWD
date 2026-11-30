module
public import MCWDClassification.ProperHolomorphicConnectivityConsequences
public import MCWDClassification.MeromorphicComponentHolomorphic
public import MCWDClassification.MeromorphicOpenMapping

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual map into the next Fatou component is open, including at
critical points. The source regularity comes from valid Fatou orbits. -/
theorem forwardComponentMap_isOpenMap (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet)
    (n : ℕ) : IsOpenMap (f.forwardComponentMap hn hz n) := by
  have hreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  exact (f.isOpenMap_restrict_regular hn (f.forwardComponent z n).isOpen hreg).codRestrict
    (fun w => (f.forwardComponentMap hn hz n w).property)

/-- The connectivity inequality for an ACTUAL proper Fatou restriction.
Properness is an explicit branch condition; the nonproper Bolsch/Ahlfors
branch remains separate. No global RH or weighted-degree input is assumed. -/
theorem proper_forwardComponent_target_connectivity_le_source
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hp : IsProperMap (f.forwardComponentMap hn hz n))
    (hthree : 3 ≤ MCWDClassification.sphereConnectivity (f.forwardComponent z (n + 1) : Set ℂ)) :
    MCWDClassification.sphereConnectivity (f.forwardComponent z (n + 1) : Set ℂ) ≤
      MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) := by
  let U := f.forwardComponent z n
  let V := f.forwardComponent z (n + 1)
  have hm : MapsTo f.representative U V := fun x hx =>
    (f.forwardComponentMap hn hz n ⟨x, hx⟩).property
  have hf : DifferentiableOn ℂ f.representative U := by
    intro w hw
    exact (f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0).differentiableAt.differentiableWithinAt
  exact MCWDClassification.proper_holomorphic_target_connectivity_le_source U V
    (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz n))
    (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz (n + 1)))
    hm hf hp (f.forwardComponentMap_isOpenMap hn hz n) hthree

end WanderingDynamics.PlaneMeromorphicMap
