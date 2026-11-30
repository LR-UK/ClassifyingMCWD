module
public import MCWDClassification.LevelComponents
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Set
namespace MCWDClassification

/-- A continuous real coordinate with countable image is constant on a
preconnected set. This separates local plaques of projected coordinate leaves. -/
theorem eq_on_preconnected_of_countable_image
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (S : Set X)
    (hS : IsPreconnected S) (hu : ContinuousOn u S)
    (hc : (u '' S).Countable) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    u x = u y := by
  apply le_antisymm
  · exact Cardinal.Real.Icc_countable_iff.mp
      (hc.mono (hS.intermediate_value hy hx hu))
  · exact Cardinal.Real.Icc_countable_iff.mp
      (hc.mono (hS.intermediate_value hx hy hu))

/-- Within an open covering chart, a set with countably many coordinate
levels has the same local connected component as the level through its base
point, provided that level is contained in the set. -/
theorem component_eq_level_of_countable_image
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (S V : Set X)
    (hu : ContinuousOn u V) (hc : (u '' (S ∩ V)).Countable)
    (x : X) (hx : x ∈ S ∩ V)
    (hlevel : {y | u y = u x} ∩ V ⊆ S) :
    connectedComponentIn (S ∩ V) x =
      connectedComponentIn ({y | u y = u x} ∩ V) x := by
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
    intro y hy
    have hsub := connectedComponentIn_subset (S ∩ V) x
    have he := eq_on_preconnected_of_countable_image u
      (connectedComponentIn (S ∩ V) x) isPreconnected_connectedComponentIn
      (hu.mono (hsub.trans inter_subset_right))
      (hc.mono (image_mono hsub)) hy (mem_connectedComponentIn hx)
    exact ⟨he, (hsub hy).2⟩
  · apply connectedComponentIn_mono x
    intro y hy
    exact ⟨hlevel hy, hy.2⟩

end MCWDClassification
