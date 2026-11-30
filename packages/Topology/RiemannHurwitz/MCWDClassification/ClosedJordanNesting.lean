module
public import MCWDClassification.JordanRegionNesting

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- For disjoint Jordan boundaries, inclusion of interiors also places
the smaller boundary strictly inside the larger one. -/
theorem closed_jordan_inside_of_inside_subset {C D : Set Plane}
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hdis : Disjoint C D) (hsub : inside C ⊆ inside D) :
    C ∪ inside C ⊆ inside D := by
  have hc := jordan_curve_isSeparating hC
  have hd := jordan_curve_isSeparating hD
  have ha := hc.absorption hd (IsRegionOf.inside C) (IsRegionOf.inside D) hsub
  rintro x (hx | hx)
  · exact ha ⟨hx, disjoint_left.mp hdis hx⟩
  · exact hsub hx

/-- Disjoint interiors of disjoint Jordan boundaries have disjoint closed
interiors as well; the boundaries cannot create contacts between them. -/
theorem disjoint_closed_jordan_of_disjoint_inside {C D : Set Plane}
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hdis : Disjoint C D) (hinside : Disjoint (inside C) (inside D)) :
    Disjoint (C ∪ inside C) (D ∪ inside D) := by
  have hc := jordan_curve_isSeparating hC
  have hd := jordan_curve_isSeparating hD
  have hCcl : C ⊆ closure (inside C) := by
    intro x hx
    apply frontier_subset_closure
    rwa [hc.frontier_inside]
  have hDcl : D ⊆ closure (inside D) := by
    intro x hx
    apply frontier_subset_closure
    rwa [hd.frontier_inside]
  apply disjoint_left.mpr
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact disjoint_left.mp hdis hx hy
  · exact disjoint_left.mp (hinside.closure_left hd.isOpen_inside) (hCcl hx) hy
  · exact disjoint_left.mp (hinside.closure_right hc.isOpen_inside) hx (hDcl hy)
  · exact disjoint_left.mp hinside hx hy

/-- The closed interiors of disjoint Jordan curves form a nested-or-disjoint family. -/
theorem disjoint_jordan_closed_inside_trichotomy {C D : Set Plane}
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hdis : Disjoint C D) :
    C ∪ inside C ⊆ D ∪ inside D ∨ D ∪ inside D ⊆ C ∪ inside C ∨
      Disjoint (C ∪ inside C) (D ∪ inside D) := by
  rcases disjoint_jordan_inside_trichotomy hC hD hdis with h | h | h
  · exact Or.inl ((closed_jordan_inside_of_inside_subset hC hD hdis h).trans subset_union_right)
  · exact Or.inr (Or.inl ((closed_jordan_inside_of_inside_subset hD hC hdis.symm h).trans subset_union_right))
  · exact Or.inr (Or.inr (disjoint_closed_jordan_of_disjoint_inside hC hD hdis h))

end MCWDClassification
