module
public import MCWDClassification.CompactFrontierSeparation

@[expose] public section
open Set
namespace MCWDClassification

/-- Compactness of the actual source closure prevents extra image limit
points. Only continuity on that compact closure is needed. -/
theorem closure_image_subset_image_closure_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {A : Set X} (hA : IsCompact (closure A))
    (hf : ContinuousOn f (closure A)) :
    closure (f '' A) ⊆ f '' closure A := by
  exact closure_minimal (image_mono subset_closure)
    (hA.image_of_continuousOn hf).isClosed

/-- The frontier inclusion in Bolsch (3.17), using compactness and the
openness of the actual image. Injectivity is neither required nor assumed. -/
theorem frontier_image_subset_image_frontier_of_compact_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {A : Set X} (hA : IsCompact (closure A))
    (hf : ContinuousOn f (closure A)) (hO : IsOpen (f '' A)) :
    frontier (f '' A) ⊆ f '' frontier A := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := closure_image_subset_image_closure_of_compact hA hf
    (frontier_subset_closure hy)
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  intro hxi
  exact hy.2 (hO.interior_eq.symm ▸ mem_image_of_mem f (interior_subset hxi))

end MCWDClassification
