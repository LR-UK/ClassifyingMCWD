module
public import MCWDClassification.FiniteRelativeBoundaryEdgePartition
public import Mathlib.Data.Finset.Filter
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- Select the actual interior edges from a finite physical subdivision.
Closed carrier coverage, common vertices and the already derived
interior/peripheral classification give an exact disjoint relative image
partition, rather than an assumed target partition. -/
theorem finite_physical_relative_open_edge_partition
    {S Ω : Set ℂ} (hΩ : IsOpen Ω) (V : Finset S) (G : Finset (Set S))
    (hcover : (⋃ A ∈ G,A) = univ)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B →
      Disjoint (A \ (V : Set S)) (B \ (V : Set S)))
    (hclass : ∀ A ∈ G,(A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Ω) ∨
      (A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' frontier Ω)) :
    ∃ F : Finset (Set S),F ⊆ G ∧
      (∀ A ∈ F,A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Ω) ∧
      Pairwise (Disjoint on fun j : F => (Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) ∧
      (⋃ j : F,(Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) =
        (S ∩ Ω) \ (Subtype.val : S → ℂ) '' (V : Set S) := by
  classical
  have hinc (A : Set S) (hAG : A ∈ G) :
      ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ S ∩ Ω ∨
      Disjoint ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) (S ∩ Ω) := by
    rcases hclass A hAG with h | h
    · left
      rintro y ⟨p,hp,rfl⟩
      exact ⟨p.property,h hp⟩
    · right
      apply disjoint_left.mpr
      rintro y ⟨p,hp,rfl⟩ hy
      have hpf := h hp
      rw [hΩ.frontier_eq] at hpf
      exact hpf.2 hy.2
  obtain ⟨F,hFG,hcoverF,hsubF⟩ := finite_relative_boundary_edge_partition
    V G (X := S ∩ Ω) inter_subset_left hcover hinc
  refine ⟨F,hFG,?_,?_,?_⟩
  · intro A hAF p hp
    exact (hsubF A hAF ⟨p,hp,rfl⟩).2
  · intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨p,hp,rfl⟩ ⟨q,hq,hqp⟩
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hqeq : q = p := Subtype.ext hqp
    exact disjoint_left.mp (hpair i.val (hFG i.property) j.val (hFG j.property) hne)
      hp (hqeq ▸ hq)
  · ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hcoverF ▸ mem_iUnion₂.mpr ⟨j.val,j.property,hj⟩
    · intro hx
      have hh := hcoverF.symm ▸ hx
      obtain ⟨A,hAF,hA⟩ := mem_iUnion₂.mp hh
      exact mem_iUnion.mpr ⟨⟨A,hAF⟩,hA⟩
end MCWDClassification
