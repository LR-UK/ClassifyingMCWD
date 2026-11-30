module
public import MCWDClassification.FiniteRelativeBoundaryEdgePartition
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- Split an exact selected native boundary into relative and ORIGINAL
peripheral arcs. The disjoint finite partition and exact relative boundary
identity are derived, with no peripheral displacement or length charge. -/
theorem selected_boundary_relative_peripheral_split
    {S X Ω : Set ℂ} (V : Finset S) (H : Finset (Set S)) (hΩ : IsOpen Ω)
    (hX : X \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S)))
    (hHX : ∀ A ∈ H,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ X)
    (hclass : ∀ A ∈ H,
      ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ Ω ∨
      ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ frontier Ω) :
    ∃ HR HP : Finset (Set S),HR ∪ HP = H ∧ Disjoint HR HP ∧
      (∀ A ∈ HR,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ Ω ∩ X) ∧
      (∀ A ∈ HP,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ frontier Ω ∩ X) ∧
      (X ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
        ⋃ A ∈ HR,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) := by
  classical
  let D := fun A : Set S => (Subtype.val : S → ℂ) '' (A \ (V : Set S))
  let HR := H.filter (fun A => D A ⊆ Ω)
  let HP := H \ HR
  have hHR : ∀ A ∈ HR,A ∈ H ∧ D A ⊆ Ω := fun A hA => Finset.mem_filter.mp hA
  have hHP : ∀ A ∈ HP,A ∈ H ∧ D A ⊆ frontier Ω := by
    intro A hA
    obtain ⟨hAH,hAR⟩ := Finset.mem_sdiff.mp hA
    refine ⟨hAH,?_⟩
    rcases hclass A hAH with h | h
    · exact False.elim (hAR (Finset.mem_filter.mpr ⟨hAH,h⟩))
    · exact h
  refine ⟨HR,HP,?_,?_,?_,?_,?_⟩
  · ext A
    simp only [Finset.mem_union,Finset.mem_sdiff,HP]
    constructor
    · rintro (h | h)
      · exact (hHR A h).1
      · exact h.1
    · intro h
      by_cases hh : A ∈ HR
      · exact Or.inl hh
      · exact Or.inr ⟨h,hh⟩
  · apply Finset.disjoint_left.mpr
    intro A hA hB
    exact (Finset.mem_sdiff.mp hB).2 hA
  · intro A hA x hx
    exact ⟨(hHR A hA).2 hx,hHX A (hHR A hA).1 hx⟩
  · intro A hA x hx
    exact ⟨(hHP A hA).2 hx,hHX A (hHP A hA).1 hx⟩
  · ext x
    constructor
    · rintro ⟨⟨hxX,hxΩ⟩,hxV⟩
      have hx : x ∈ ⋃ A ∈ H,D A := hX ▸ ⟨hxX,hxV⟩
      obtain ⟨A,hAH,hxA⟩ := mem_iUnion₂.mp hx
      have hAΩ : D A ⊆ Ω := by
        rcases hclass A hAH with h | h
        · exact h
        · exact False.elim (((hΩ.frontier_eq ▸ h hxA).2) hxΩ)
      exact mem_iUnion₂.mpr ⟨A,Finset.mem_filter.mpr ⟨hAH,hAΩ⟩,hxA⟩
    · intro hx
      obtain ⟨A,hAR,hxA⟩ := mem_iUnion₂.mp hx
      have hx : x ∈ X \ ((Subtype.val : S → ℂ) '' (V : Set S)) := by
        rw [hX]
        exact mem_iUnion₂.mpr ⟨A,(hHR A hAR).1,hxA⟩
      exact ⟨⟨hx.1,(hHR A hAR).2 hxA⟩,hx.2⟩
end MCWDClassification
