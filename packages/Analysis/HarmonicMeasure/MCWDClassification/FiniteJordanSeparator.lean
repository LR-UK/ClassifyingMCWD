module
public import MCWDClassification.FiniteJordanComponentDescription
public import MCWDClassification.FiniteJordanExterior

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- If a finite disjoint Jordan family separates two points off its curves,
one member already separates them into its inside and outside. -/
theorem exists_jordan_separator_of_finite_family
    (s : Finset (Set Plane)) (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (p q : Plane) (hp : ∀ C ∈ s, p ∉ C) (hq : ∀ C ∈ s, q ∉ C)
    (hsep : q ∉ connectedComponentIn (⋃ C ∈ s, C)ᶜ p) :
    ∃ C ∈ s, (p ∈ inside C ∧ q ∈ outside C) ∨ (p ∈ outside C ∧ q ∈ inside C) := by
  classical
  have hout : ∀ C ∈ s, q ∉ inside C → q ∈ outside C := by
    intro C hCs hn
    have h : q ∈ inside C ∪ outside C := by
      rw [inside_union_outside]
      exact hq C hCs
    exact h.resolve_left hn
  by_cases hpin : ∃ C ∈ s, p ∈ inside C
  · obtain ⟨D, hDs, t, hts, hpD, hpout, heq⟩ :=
      exists_bounded_jordan_component_description s hC hdis p hp hpin
    by_cases hqD : q ∈ inside D
    · have hqK : q ∈ ⋃ C ∈ t, C ∪ inside C := by
        by_contra hn
        apply hsep
        rw [heq]
        exact ⟨hqD, hn⟩
      obtain ⟨C, h⟩ := mem_iUnion.mp hqK
      obtain ⟨hCt, hqC⟩ := mem_iUnion.mp h
      refine ⟨C, hts hCt, Or.inr ⟨hpout C hCt, ?_⟩⟩
      exact hqC.resolve_left (hq C (hts hCt))
    · exact ⟨D, hDs, Or.inl ⟨hpD, hout D hDs hqD⟩⟩
  · have hpout : ∀ C ∈ s, p ∈ outside C := by
      intro C hCs
      have h : p ∈ inside C ∪ outside C := by
        rw [inside_union_outside]
        exact hp C hCs
      exact h.resolve_left (fun hpC => hpin ⟨C, hCs, hpC⟩)
    have heq := connectedComponentIn_finite_jordan_exterior s hC hdis p hpout
    have hqK : q ∈ ⋃ C ∈ s, C ∪ inside C := by
      by_contra hn
      apply hsep
      rw [heq]
      exact hn
    obtain ⟨C, h⟩ := mem_iUnion.mp hqK
    obtain ⟨hCs, hqC⟩ := mem_iUnion.mp h
    exact ⟨C, hCs, Or.inr ⟨hpout C hCs, hqC.resolve_left (hq C hCs)⟩⟩

end MCWDClassification
