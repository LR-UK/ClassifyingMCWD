module
public import MCWDClassification.FiniteJordanSeparator

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Compact frontiers transfer exactly through open embeddings into a
Hausdorff space: compactness prevents new frontier points outside the image. -/
theorem image_frontier_of_compact_openEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Topology.IsOpenEmbedding f)
    (Q : Set X) (hQ : IsCompact Q) :
    f '' frontier Q = frontier (f '' Q) := by
  have heq : f ⁻¹' frontier (f '' Q) = frontier Q := by
    rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
      preimage_image_eq _ hf.injective]
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact (heq.symm ▸ hx : x ∈ f ⁻¹' frontier (f '' Q))
  · intro y hy
    have hyQ : y ∈ f '' Q := (hQ.image hf.continuous).isClosed.closure_subset
      (frontier_subset_closure hy)
    obtain ⟨x, hx, rfl⟩ := hyQ
    refine ⟨x, ?_, rfl⟩
    exact heq ▸ (show x ∈ f ⁻¹' frontier (f '' Q) from hy)

/-- The component off a frontier containing an interior point stays inside. -/
theorem connectedComponentIn_compl_frontier_subset_interior
    {X : Type*} [TopologicalSpace X] (Q : Set X) {p : X}
    (hp : p ∈ interior Q) :
    connectedComponentIn (frontier Q)ᶜ p ⊆ interior Q := by
  have hpcomp : p ∈ connectedComponentIn (frontier Q)ᶜ p :=
    mem_connectedComponentIn (fun h => h.2 hp)
  have hcover : connectedComponentIn (frontier Q)ᶜ p ⊆ interior Q ∪ interior Qᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact connectedComponentIn_subset _ _
  have hdis : Disjoint (interior Q) (interior Qᶜ) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (interior_subset hy) (interior_subset hx)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    isOpen_interior isOpen_interior hdis hcover ⟨p, hpcomp, hp⟩

/-- If a closed planar neighbourhood has finite disjoint Jordan boundary,
one boundary curve separates each interior point from any exterior point. -/
theorem exists_jordan_separator_of_closed_frontier
    (Q : Set Plane) (hQ : IsClosed Q) (s : Finset (Set Plane))
    (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Q = ⋃ C ∈ s, C)
    (p q : Plane) (hp : p ∈ interior Q) (hq : q ∉ Q) :
    ∃ C ∈ s, (p ∈ inside C ∧ q ∈ outside C) ∨ (p ∈ outside C ∧ q ∈ inside C) := by
  have hmem : ∀ C ∈ s, C ⊆ frontier Q := by
    intro C hCs x hx
    rw [hfront]
    exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCs, hx⟩⟩
  apply exists_jordan_separator_of_finite_family s hC hdis p q
  · intro C hCs hpC
    exact (hmem C hCs hpC).2 hp
  · intro C hCs hqC
    exact hq (hQ.closure_subset (frontier_subset_closure (hmem C hCs hqC)))
  · rw [← hfront]
    intro hqp
    exact hq (interior_subset (connectedComponentIn_compl_frontier_subset_interior Q hp hqp))

end MCWDClassification
