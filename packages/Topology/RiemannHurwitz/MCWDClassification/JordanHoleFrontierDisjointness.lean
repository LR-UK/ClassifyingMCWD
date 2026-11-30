module
public import MCWDClassification.ClosedJordanNesting

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Actual frontier membership excludes nested redundant holes: if each
Jordan interior avoids U and each boundary lies on the frontier of U,
the filled holes are pairwise disjoint. -/
theorem jordan_filled_holes_disjoint_of_frontier
    {U : Set Plane} (s : Finset (Set Plane))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : ∀ C ∈ s, C ⊆ frontier U)
    (havoid : ∀ C ∈ s, Disjoint U (inside C)) :
    ∀ C ∈ s, ∀ D ∈ s, C ≠ D →
      Disjoint (C ∪ inside C) (D ∪ inside D) := by
  have hnot : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → ¬ inside C ⊆ inside D := by
    intro C hCs D hDs hCD hsub
    obtain ⟨x, hx⟩ := (hJ C hCs).isConnected.nonempty
    have hcl : x ∈ closure U := frontier_subset_closure (hfront C hCs hx)
    have hxD : x ∈ inside D :=
      closed_jordan_inside_of_inside_subset (hJ C hCs) (hJ D hDs)
        (hdis C hCs D hDs hCD) hsub (Or.inl hx)
    exact disjoint_left.mp
      ((havoid D hDs).closure_left (jordan_curve_isSeparating (hJ D hDs)).isOpen_inside)
      hcl hxD
  intro C hCs D hDs hCD
  rcases disjoint_jordan_inside_trichotomy (hJ C hCs) (hJ D hDs)
      (hdis C hCs D hDs hCD) with h | h | h
  · exact False.elim (hnot C hCs D hDs hCD h)
  · exact False.elim (hnot D hDs C hCs (Ne.symm hCD) h)
  · exact disjoint_closed_jordan_of_disjoint_inside (hJ C hCs) (hJ D hDs)
      (hdis C hCs D hDs hCD) h

/-- Apply frontier nonredundancy to the actual finite-Jordan cell
expression, without assuming disjointness of the filled holes. -/
theorem jordan_filled_holes_disjoint_of_cell
    {U V : Set Plane} (s : Finset (Set Plane))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : ∀ C ∈ s, C ⊆ frontier U)
    (hcell : U = V \ ⋃ C ∈ s, C ∪ inside C) :
    ∀ C ∈ s, ∀ D ∈ s, C ≠ D →
      Disjoint (C ∪ inside C) (D ∪ inside D) := by
  apply jordan_filled_holes_disjoint_of_frontier s hJ hdis hfront
  intro C hCs
  apply disjoint_left.mpr
  intro x hx hxC
  have hxu := hcell.subset hx
  exact hxu.2 (mem_iUnion₂.mpr ⟨C, hCs, Or.inr hxC⟩)

end MCWDClassification
