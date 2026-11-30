module
public import MCWDClassification.MeromorphicSpherePreimages
public import MCWDClassification.OnePointClusterTransport

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Topology OnePoint
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Finite source boundary cluster sets for the actual meromorphic
preimage component lie in the target's spherical frontier. Tau Ceti's
existing cluster-set convention is used without a replacement definition. -/
theorem preimageComponent_clusterSet_subset_frontier
    (f : PlaneMeromorphicMap) {V : Set ℂ} (hV : IsOpen V)
    {a : ℂ} (ha : a ∈ f.regularPreimage V) {b : ℂ}
    (hb : b ∈ frontier (connectedComponentIn (f.regularPreimage V) a)) :
    TauCeti.clusterSetOn (FunctionTheory.meromorphicSphereValue f.representative)
      (connectedComponentIn (f.regularPreimage V) a) b ⊆
        frontier (((↑) : ℂ → OnePoint ℂ) '' V) := by
  rw [TauCeti.clusterSetOn_eq_singleton_of_tendsto (frontier_subset_closure hb)
    (FunctionTheory.continuous_meromorphicSphereValue f.normal).continuousAt.continuousWithinAt]
  exact singleton_subset_iff.mpr (f.preimageComponent_frontier_sphereValue hV ha hb)

/-- Bolsch's finite-point spherical cluster condition for actual forward
Fatou components. Infinity is explicitly the exceptional source point. -/
theorem forwardComponent_spherical_clusterSet_subset_frontier
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {b : ℂ}
    (hb : (b : OnePoint ℂ) ∈ frontier
      (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z n : Set ℂ))) :
    TauCeti.clusterSetOn
      (fun q : OnePoint ℂ => q.elim (∞ : OnePoint ℂ)
        (FunctionTheory.meromorphicSphereValue f.representative))
      (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z n : Set ℂ)) (b : OnePoint ℂ) ⊆
        frontier (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z (n + 1) : Set ℂ)) := by
  rw [MCWDClassification.clusterSetOn_onePoint_elim_at_coe]
  have hb' := (MCWDClassification.coe_mem_frontier_onePoint_image_iff _ _).mp hb
  rw [TauCeti.clusterSetOn_eq_singleton_of_tendsto (frontier_subset_closure hb')
    (FunctionTheory.continuous_meromorphicSphereValue f.normal).continuousAt.continuousWithinAt]
  exact singleton_subset_iff.mpr (f.forwardComponent_frontier_sphereValue hn hz n hb')

end WanderingDynamics.PlaneMeromorphicMap
