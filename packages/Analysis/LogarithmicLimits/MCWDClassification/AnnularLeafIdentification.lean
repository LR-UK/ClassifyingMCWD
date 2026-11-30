module
public import MCWDClassification.AnnularCompactLeaves
public import MCWDClassification.SingularAnalyticFoliations

@[expose] public section
open Set Function
namespace MCWDClassification

/-- If the projected arc exhausts the downstairs level component, it also
exhausts the projected upstairs component. This identifies the result with
the chosen foliation's projection formula, without assuming connected fibres. -/
theorem projected_component_eq_of_exhausting_arc
    {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [PreconnectedSpace T]
    (π : X → Y) (hπ : Continuous π) (v : X → ℝ) (u : Y → ℝ)
    (hu : ∀ x, u (π x) = v x) (β : T → X) (hβ : Continuous β)
    (t : T) (heq : π '' range β = levelComponent u (π (β t))) :
    π '' levelComponent v (β t) = levelComponent u (π (β t)) := by
  have hlev : range β ⊆ {x | v x = v (β t)} := by
    rintro x ⟨s, rfl⟩
    have hm : π (β s) ∈ levelComponent u (π (β t)) :=
      heq ▸ (show π (β s) ∈ π '' range β from ⟨β s, ⟨s, rfl⟩, rfl⟩)
    have h := levelComponent_subset u (π (β t)) hm
    change u (π (β s)) = u (π (β t)) at h
    change v (β s) = v (β t)
    simpa only [hu] using h
  have hsub : range β ⊆ levelComponent v (β t) :=
    (isPreconnected_range hβ).subset_connectedComponentIn ⟨t, rfl⟩ hlev
  apply Subset.antisymm
  · exact (mapsTo_levelComponent v u π hπ (fun x => (hu x).symm) (β t)).image_subset
  · rw [← heq]
    exact image_mono hsub

end MCWDClassification

