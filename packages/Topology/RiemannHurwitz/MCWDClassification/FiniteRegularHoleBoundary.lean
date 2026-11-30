module
public import MCWDClassification.FiniteDiscExcisionTopology

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- The actual closure and frontier after deleting a finite disjoint
family of regular closed discs. New boundary curves are the original disc
frontiers; no boundary or cell decomposition is assumed for the remainder. -/
theorem finite_regular_hole_closure_frontier
    {X I : Type*} [TopologicalSpace X] [Finite I] {S : Set X} (hS : IsOpen S) (O : I → Set X)
    (hO : ∀ i, IsOpen (O i)) (hOS : ∀ i, closure (O i) ⊆ S)
    (hreg : ∀ i, interior (closure (O i)) = O i)
    (hdis : Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j)))) :
    closure (S \ ⋃ i, closure (O i)) = closure S \ ⋃ i, O i ∧
      frontier (S \ ⋃ i, closure (O i)) = frontier S ∪ ⋃ i, frontier (O i) := by
  classical
  have hA : IsClosed (⋃ i, closure (O i)) :=
    isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  have hAS : (⋃ i, closure (O i)) ⊆ S := iUnion_subset hOS
  have hI : interior (⋃ i, closure (O i)) = ⋃ i, O i := by
    rw [interior_iUnion_finite_disjoint_closed _ (fun _ => isClosed_closure) hdis]
    exact iUnion_congr hreg
  have hC : closure (S \ ⋃ i, closure (O i)) = closure S \ ⋃ i, O i := by
    rw [closure_sdiff_closed_subset_open hS hA hAS, hI]
  refine ⟨hC, ?_⟩
  rw [(hS.sdiff hA).frontier_eq, hC, hS.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨hxS, hxO⟩, hxR⟩
    by_cases hxin : x ∈ S
    · have hxA : x ∈ ⋃ i, closure (O i) := by
        by_contra hn
        exact hxR ⟨hxin, hn⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxA
      right
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [(hO i).frontier_eq]
      exact ⟨hxi, fun hx => hxO (mem_iUnion.mpr ⟨i, hx⟩)⟩
    · exact Or.inl ⟨hxS, hxin⟩
  · intro hx
    rcases hx with hx | hx
    · refine ⟨⟨hx.1, ?_⟩, fun hz => hx.2 hz.1⟩
      intro hxO
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxO
      exact hx.2 (hOS i (subset_closure hxi))
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [(hO i).frontier_eq] at hxi
      refine ⟨⟨subset_closure (hOS i hxi.1), ?_⟩,
        fun hz => hz.2 (mem_iUnion.mpr ⟨i, hxi.1⟩)⟩
      intro hxO
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxO
      by_cases hij : i = j
      · exact hxi.2 (hij.symm ▸ hxj)
      · exact disjoint_left.mp (hdis hij) hxi.1 (subset_closure hxj)

end MCWDClassification