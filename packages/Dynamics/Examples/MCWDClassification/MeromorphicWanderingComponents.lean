module
public import MCWDClassification.MeromorphicFatouInvariance
public import Mathlib.Topology.Sets.Opens

@[expose] public section
open Set Function Filter TopologicalSpace
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The meromorphic version of the existing ComplexDynamics Fatou-component predicate. -/
def IsFatouComponent (f : PlaneMeromorphicMap) (U : Set ℂ) : Prop :=
  ∃ z ∈ f.fatouSet, U = f.fatouComponent z

/-- The same wandering condition as in ComplexDynamics, with the valid-orbit
meromorphic Fatou set: no two forward images belong to the same component. -/
def IsWanderingDomain (f : PlaneMeromorphicMap) (U : Set ℂ) : Prop :=
  f.IsFatouComponent U ∧ ∀ z ∈ U, ∀ n m : ℕ, n ≠ m →
    f.fatouComponent ((f.representative^[n]) z) ≠
      f.fatouComponent ((f.representative^[m]) z)

theorem IsFatouComponent.subset_fatouSet {f : PlaneMeromorphicMap} {U : Set ℂ}
    (hU : f.IsFatouComponent U) : U ⊆ f.fatouSet := by
  obtain ⟨z, _, rfl⟩ := hU
  exact f.fatouComponent_subset_fatouSet z

/-- Forward components are actual open plane domains. -/
def forwardComponent (f : PlaneMeromorphicMap) (z : ℂ) (n : ℕ) : Opens ℂ :=
  ⟨f.fatouComponent ((f.representative^[n]) z), f.isOpen_fatouComponent _⟩

/-- Distinct components along a wandering orbit are disjoint. -/
theorem IsWanderingDomain.forward_components_disjoint
    {f : PlaneMeromorphicMap} {U : Set ℂ} (hU : f.IsWanderingDomain U)
    {z : ℂ} (hz : z ∈ U) {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (f.forwardComponent z n : Set ℂ) (f.forwardComponent z m : Set ℂ) := by
  apply Set.disjoint_left.mpr
  intro w hwn hwm
  exact hU.2 z hz n m hnm
    ((connectedComponentIn_eq hwn).trans (connectedComponentIn_eq hwm).symm)

/-- Each forward wandering component omits two distinct orbit points.
These are the omitted values needed by the uniformisation bridge. -/
theorem IsWanderingDomain.forward_component_omits_two
    {f : PlaneMeromorphicMap} {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    ∃ a b : ℂ, a ≠ b ∧ a ∉ f.forwardComponent z n ∧ b ∉ f.forwardComponent z n := by
  have hzF := hU.1.subset_fatouSet hz
  have hm (k : ℕ) : (f.representative^[k]) z ∈ f.forwardComponent z k :=
    mem_connectedComponentIn (f.iterate_mem_fatouSet hn hzF k)
  refine ⟨(f.representative^[n + 1]) z, (f.representative^[n + 2]) z, ?_, ?_, ?_⟩
  · intro heq
    exact hU.2 z hz (n + 1) (n + 2) (by omega) (congrArg f.fatouComponent heq)
  · intro ha
    exact Set.disjoint_left.mp (hU.forward_components_disjoint hz (n := n) (m := n + 1) (by omega)) ha (hm _)
  · intro hb
    exact Set.disjoint_left.mp (hU.forward_components_disjoint hz (n := n) (m := n + 2) (by omega)) hb (hm _)

/-- The actual one-step map between successive forward Fatou components. -/
def forwardComponentMap (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet)
    (n : ℕ) : f.forwardComponent z n → f.forwardComponent z (n + 1) := fun w =>
  ⟨f.representative w, by
    have h := f.iterate_image_fatouComponent_subset hn (f.iterate_mem_fatouSet hn hz n) 1
      (show f.representative w ∈ (f.representative^[1]) '' f.fatouComponent ((f.representative^[n]) z)
        from ⟨w, w.property, rfl⟩)
    change f.representative w ∈ f.fatouComponent ((f.representative^[n + 1]) z)
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h⟩

/-- Restricting a nonconstant meromorphic function to a Fatou component
cannot make it constant, by the meromorphic identity principle. -/
theorem forwardComponentMap_nonconstant (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet)
    (n : ℕ) : ¬ ∃ c, ∀ w, f.forwardComponentMap hn hz n w = c := by
  rintro ⟨c, hc⟩
  let a := (f.representative^[n]) z
  have ha : a ∈ f.forwardComponent z n :=
    mem_connectedComponentIn (f.iterate_mem_fatouSet hn hz n)
  have he : f.representative =ᶠ[𝓝 a] fun _ => (c : ℂ) := by
    filter_upwards [(f.forwardComponent z n).isOpen.mem_nhds ha] with w hw
    exact congrArg Subtype.val (hc ⟨w, hw⟩)
  exact hn ⟨c, f.eq_const_of_eventuallyEq he⟩

end WanderingDynamics.PlaneMeromorphicMap
