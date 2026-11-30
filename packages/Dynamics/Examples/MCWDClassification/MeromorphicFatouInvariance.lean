module
public import MCWDClassification.MeromorphicFatouForward
public import MCWDClassification.MeromorphicOpenMapping

@[expose] public section
open Set Function
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The Fatou set of a nonconstant meromorphic plane map is forward invariant.
Normality descends through the open restriction, without excluding critical points. -/
theorem mem_fatouSet_image (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ}
    (hz : z ∈ f.fatouSet) : f.representative z ∈ f.fatouSet := by
  obtain ⟨U, hU, hzU, hvalid, hnormal⟩ := hz
  apply f.mem_fatouSet_image_of_open_neighborhood hzU hvalid hnormal
  apply f.isOpenMap_restrict_regular hn hU
  intro w hw
  exact hvalid hw 0

/-- All forward iterates of a Fatou point remain in the Fatou set. -/
theorem iterate_mem_fatouSet (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ}
    (hz : z ∈ f.fatouSet) (n : ℕ) :
    (f.representative^[n]) z ∈ f.fatouSet := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using f.mem_fatouSet_image hn ih

/-- The iterate image of a component lies in the component through the
iterate of its base point. This supplies the actual forward component maps. -/
theorem iterate_image_fatouComponent_subset (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) {z : ℂ}
    (hz : z ∈ f.fatouSet) (n : ℕ) :
    (f.representative^[n]) '' f.fatouComponent z ⊆
      f.fatouComponent ((f.representative^[n]) z) := by
  apply (f.isConnected_iterate_image_fatouComponent hz n).isPreconnected.subset_connectedComponentIn
  · exact ⟨z, mem_connectedComponentIn hz, rfl⟩
  · rintro w ⟨x, hx, rfl⟩
    exact f.iterate_mem_fatouSet hn (f.fatouComponent_subset_fatouSet z hx) n

end WanderingDynamics.PlaneMeromorphicMap
