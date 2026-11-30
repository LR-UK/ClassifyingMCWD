module
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Disjoint

@[expose] public section
open Set
namespace MCWDClassification

/-- In a finite nested-or-disjoint family, maximal members are pairwise
disjoint and have the same union as the original family. -/
theorem exists_disjoint_subfamily_same_union
    {X : Type*} (s : Finset (Set X))
    (hfamily : ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    ∃ t : Finset (Set X), t ⊆ s ∧
      (∀ A ∈ t, ∀ B ∈ t, A ≠ B → Disjoint A B) ∧
      ⋃₀ (t : Set (Set X)) = ⋃₀ (s : Set (Set X)) := by
  classical
  let t := s.filter (fun A => Maximal (fun B => B ∈ s) A)
  have ht : ∀ A ∈ t, Maximal (fun B => B ∈ s) A := by
    intro A hA
    exact (Finset.mem_filter.mp hA).2
  have hts : t ⊆ s := Finset.filter_subset _ _
  refine ⟨t, hts, ?_, ?_⟩
  · intro A hA B hB hne
    rcases hfamily A (hts hA) B (hts hB) with h | h | h
    · exact False.elim (hne (Subset.antisymm h ((ht A hA).2 (hts hB) h)))
    · exact False.elim (hne (Subset.antisymm ((ht B hB).2 (hts hA) h) h))
    · exact h
  · apply Subset.antisymm
    · rintro x ⟨A, hA, hx⟩
      exact ⟨A, hts hA, hx⟩
    · rintro x ⟨A, hA, hx⟩
      obtain ⟨B, hAB, hB⟩ := s.exists_le_maximal hA
      exact ⟨B, Finset.mem_filter.mpr ⟨hB.1, hB⟩, hAB hx⟩

end MCWDClassification
