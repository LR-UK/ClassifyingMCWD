module
public import MCWDClassification.EntireBakerWandering
public import MCWDClassification.External.WanderingDynamics.EntireDynamicsCompatibility
public import MCWDClassification.MeromorphicGlobalBehaviour

@[expose] public section
open Set Filter
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual entire and meromorphic wandering predicates agree. -/
theorem isWanderingDomain_iff_of_entire (f : PlaneMeromorphicMap)
    (hent : AnalyticOnNhd ℂ f.representative univ) (U : Set ℂ) :
    f.IsWanderingDomain U ↔ ComplexDynamics.IsWanderingDomain f.representative U := by
  simp only [IsWanderingDomain, IsFatouComponent, fatouComponent,
    ComplexDynamics.IsWanderingDomain, ComplexDynamics.IsFatouComponent,
    f.fatouSet_eq_of_entire hent]

/-- For an entire map, simple connectivity of the initial wandering component
implies simple connectivity of every actual forward component. Baker's
boundedness argument and the bounded-component propagation proof are retained
from WanderingDynamics; nonconstancy follows from the wandering hypothesis. -/
theorem forwardComponent_simplyConnected_of_entire
    (f : PlaneMeromorphicMap) (hent : AnalyticOnNhd ℂ f.representative univ)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) (hsc : IsSimplyConnected U)
    {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    SimplyConnectedSpace (f.forwardComponent z n) := by
  let V : ℕ → Set ℂ := fun k => f.forwardComponent z k
  have hzero : V 0 = U := f.forwardComponent_zero_eq hU hz
  have he := f.fatouSet_eq_of_entire hent
  have hfatou := hU.1.subset_fatouSet hz
  have hV : ∀ k, ComplexDynamics.IsFatouComponent f.representative (V k) := by
    intro k
    refine ⟨(f.representative^[k]) z, ?_, ?_⟩
    · rw [← he]
      exact f.iterate_mem_fatouSet hU.nonconstant hfatou k
    · change connectedComponentIn f.fatouSet _ = _
      rw [he]
  have hwand : ComplexDynamics.IsWanderingDomain f.representative (V 0) := by
    rw [hzero]
    exact (f.isWanderingDomain_iff_of_entire hent U).mp hU
  have hall := MCWDClassification.EntireFatou.later_wandering_fatou_components_simplyConnected
    f.representative (fun w => (hent w (mem_univ w)).differentiableAt)
    hU.nonconstant V hwand hV (hzero.symm ▸ hsc) (by
      intro k w
      exact f.iterate_image_fatouComponent_subset hU.nonconstant hfatou k
        ⟨w, w.property, rfl⟩)
  exact hall n

end WanderingDynamics.PlaneMeromorphicMap
