module
public import MCWDClassification.ClosedJordanRegionRemoval
public import MCWDClassification.ClosedJordanNesting
public import MCWDClassification.FiniteNestedFamily

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Pairwise disjoint boundary curves may enclose nested interiors. Removing
all their closed interiors still preserves preconnectedness: the maximal
closed interiors are disjoint and have exactly the same union. -/
theorem isPreconnected_sdiff_nested_jordan_interiors
    (s : Finset (Set Plane)) {S : Set Plane}
    (hS : IsOpen S) (hcS : IsPreconnected S)
    (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ s, C ∪ inside C ⊆ S)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) :
    IsPreconnected (S \ ⋃ C ∈ s, C ∪ inside C) := by
  classical
  let K : Set Plane → Set Plane := fun C => C ∪ inside C
  let q := s.image K
  have hfamily : ∀ A ∈ q, ∀ B ∈ q, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    obtain ⟨C, hCs, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hB
    by_cases heq : C = D
    · subst D; exact Or.inl Subset.rfl
    · exact disjoint_jordan_closed_inside_trichotomy (hC C hCs) (hC D hDs)
        (hdis C hCs D hDs heq)
  obtain ⟨t, htq, ht, hunion⟩ := exists_disjoint_subfamily_same_union q hfamily
  have hsel : ∀ A : ↥t, ∃ C, C ∈ s ∧ K C = A.val := by
    intro A
    exact Finset.mem_image.mp (htq A.property)
  choose C hCs hCeq using hsel
  have hp := isPreconnected_sdiff_finite_closed_jordan_interiors C Finset.univ S hS hcS
    (fun A _ => hC (C A) (hCs A))
    (fun A _ => hCS (C A) (hCs A))
    (by
      intro A _ B _ hne
      change Disjoint (K (C A)) (K (C B))
      rw [hCeq A, hCeq B]
      exact ht A A.property B B.property (fun heq => hne (Subtype.ext heq)))
  have hselected : (⋃ A ∈ (Finset.univ : Finset ↥t), K (C A)) = ⋃₀ (t : Set (Set Plane)) := by
    simp only [Finset.mem_univ, iUnion_true, hCeq]
    ext x
    simp only [mem_iUnion, mem_sUnion, Finset.mem_coe]
    constructor
    · rintro ⟨A, hx⟩
      exact ⟨A, A.property, hx⟩
    · rintro ⟨A, hA, hx⟩
      exact ⟨⟨A, hA⟩, hx⟩
  have horiginal : (⋃ D ∈ s, K D) = ⋃₀ (q : Set (Set Plane)) := by
    ext x
    simp only [mem_iUnion, mem_sUnion, Finset.mem_coe]
    constructor
    · rintro ⟨D, hDs, hx⟩
      exact ⟨K D, Finset.mem_image.mpr ⟨D, hDs, rfl⟩, hx⟩
    · rintro ⟨A, hA, hx⟩
      obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨D, hDs, hx⟩
  change IsPreconnected (S \ ⋃ D ∈ s, K D)
  change IsPreconnected (S \ ⋃ A ∈ (Finset.univ : Finset ↥t), K (C A)) at hp
  rwa [hselected, hunion, ← horiginal] at hp

end MCWDClassification
