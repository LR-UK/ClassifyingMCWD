module
public import MCWDClassification.MeromorphicWanderingComponents
public import BoundedWanderingDomains.Surfaces.PlaneReading
public import BoundedWanderingDomains.Surfaces.LocalCoveringDiscs

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Forward Fatou components are connected open Riemann surfaces. -/
theorem forwardComponent_connectedSpace (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet)
    (n : ℕ) : ConnectedSpace (f.forwardComponent z n) :=
  Subtype.connectedSpace (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz n))

/-- Holomorphicity of the actual restrictions uses the existing open-submanifold
bridges from BoundedWanderingDomains, not an extra system hypothesis. -/
theorem forwardComponentMap_holomorphic (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet)
    (n : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f.forwardComponentMap hn hz n) := by
  apply (mdifferentiable_subtypeVal_comp_iff (f.forwardComponent z (n + 1)) _).mp
  intro w
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
    (fun v : f.forwardComponent z n => f.representative v) w
  apply mdifferentiableAt_subtype_iff.mpr
  have ha : AnalyticAt ℂ f.representative w :=
    f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) w.property) 0
  exact ha.differentiableAt.mdifferentiableAt

end WanderingDynamics.PlaneMeromorphicMap
