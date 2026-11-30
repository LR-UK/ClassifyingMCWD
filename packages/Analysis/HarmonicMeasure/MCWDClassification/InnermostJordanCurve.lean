module
public import MCWDClassification.ClosedJordanNesting
public import Mathlib.Order.Preorder.Finite

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Among finitely many disjoint Jordan curves containing a point in their
interiors, an innermost one is contained in every other such interior. -/
theorem exists_innermost_jordan_curve
    (s : Finset (Set Plane)) (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (p : Plane) (hp : ∃ C ∈ s, p ∈ inside C) :
    ∃ D ∈ s, p ∈ inside D ∧ ∀ C ∈ s, p ∈ inside C → inside D ⊆ inside C := by
  classical
  let t := s.filter (fun C => p ∈ inside C)
  have ht : t.Nonempty := by
    obtain ⟨C, hCs, hpC⟩ := hp
    exact ⟨C, Finset.mem_filter.mpr ⟨hCs, hpC⟩⟩
  obtain ⟨D, hD⟩ := Finset.exists_minimalFor (fun C : Set Plane => inside C) t ht
  have hDs := (Finset.mem_filter.mp hD.1).1
  have hpD := (Finset.mem_filter.mp hD.1).2
  refine ⟨D, hDs, hpD, ?_⟩
  intro C hCs hpC
  by_cases heq : C = D
  · subst C; exact Subset.rfl
  rcases disjoint_jordan_inside_trichotomy (hC D hDs) (hC C hCs)
      (hdis D hDs C hCs (fun h => heq h.symm)) with h | h | h
  · exact h
  · exact hD.2 (Finset.mem_filter.mpr ⟨hCs, hpC⟩) h
  · exact False.elim (disjoint_left.mp h hpD hpC)

/-- A point in an innermost region lies outside every strictly enclosed
curve, provided it lies on none of the boundary curves. -/
theorem outside_inner_curve_of_innermost
    {D C : Set Plane} (hD : TauCeti.IsJordanCurve D) (hC : TauCeti.IsJordanCurve C)
    (hdis : Disjoint D C) (p : Plane) (hpC : p ∉ C)
    (hmin : p ∈ inside C → inside D ⊆ inside C)
    (hCD : C ∪ inside C ⊆ inside D) : p ∈ outside C := by
  have hnot : p ∉ inside C := by
    intro hp
    have hDC := closed_jordan_inside_of_inside_subset hD hC hdis (hmin hp)
    obtain ⟨x, hx⟩ := hD.isConnected.nonempty
    have hxi : x ∈ inside D := hCD (Or.inr (hDC (Or.inl hx)))
    exact hxi.1 hx
  have hcover : p ∈ inside C ∪ outside C := by
    rw [inside_union_outside]
    exact hpC
  exact hcover.resolve_left hnot

end MCWDClassification
