module
public import MCWDClassification.FiniteJordanComponentHoles
public import MCWDClassification.FiniteJordanExterior
public import MCWDClassification.CompactFrontierSeparation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Schoenflies
namespace MCWDClassification

/-- The actual closed bounded side of a Jordan curve. -/
theorem closure_jordan_inside {C : Set Plane} (hC : TauCeti.IsJordanCurve C) :
    closure (inside C) = C ∪ inside C := by
  rw [(IsRegionOf.inside C).closure_eq (jordan_curve_isSeparating hC), union_comm]

/-- Jordan interiors are regular open sets. -/
theorem interior_closure_jordan_inside {C : Set Plane} (hC : TauCeti.IsJordanCurve C) :
    interior (closure (inside C)) = inside C := by
  have hc := jordan_curve_isSeparating hC
  have hdis := (disjoint_inside_outside.closure_left hc.isOpen_outside).mono_left
    (interior_subset : interior (closure (inside C)) ⊆ closure (inside C))
  have hdisCl := hdis.closure_right isOpen_interior
  apply Subset.antisymm
  · intro x hx
    by_contra hxn
    have hxC : x ∈ C := ((closure_jordan_inside hC).subset (interior_subset hx)).resolve_right hxn
    exact disjoint_left.mp hdisCl hx ((IsRegionOf.outside C).subset_closure hc hxC)
  · exact hc.isOpen_inside.subset_interior_iff.mpr subset_closure

/-- A bounded connected open domain with a specified finite disjoint
Jordan frontier is the actual outer Jordan interior minus its specified
inner filled holes. Containment and exclusion of the outer curve are
proved outputs of the existing component construction. -/
theorem exists_bounded_jordan_domain_cell
    {U : Set Plane} (hU : IsOpen U) (hUc : IsConnected U) (hUk : IsCompact (closure U))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    ∃ D ∈ s, ∃ t : Finset (Set Plane), t ⊆ s ∧ D ∉ t ∧
      (∀ C ∈ t, C ∪ inside C ⊆ inside D) ∧
      U = inside D \ ⋃ C ∈ t, C ∪ inside C := by
  classical
  obtain ⟨p, hp⟩ := hUc.nonempty
  have hUoff : U ⊆ (frontier U)ᶜ := by
    intro x hx hxf
    exact hxf.2 (hU.interior_eq.symm ▸ hx)
  have hcomp : connectedComponentIn (frontier U)ᶜ p = U := by
    apply Subset.antisymm
    · simpa only [hU.interior_eq] using
        connectedComponentIn_compl_frontier_subset_interior U (hU.interior_eq.symm ▸ hp)
    · exact hUc.isPreconnected.subset_connectedComponentIn hp hUoff
  have hcompS : connectedComponentIn (⋃ C ∈ s, C)ᶜ p = U := by
    rw [← hfront]
    exact hcomp
  have hpC : ∀ C ∈ s, p ∉ C := by
    intro C hCs hpC
    apply hUoff hp
    rw [hfront]
    exact mem_iUnion₂.mpr ⟨C, hCs, hpC⟩
  have hpin : ∃ C ∈ s, p ∈ inside C := by
    by_contra hn
    have hpout : ∀ C ∈ s, p ∈ outside C := by
      intro C hCs
      have hc : p ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hpC C hCs
      exact hc.resolve_left (fun h => hn ⟨C, hCs, h⟩)
    have hExt := connectedComponentIn_finite_jordan_exterior s hJ hdis p hpout
    rw [hcompS] at hExt
    let K := ⋃ C ∈ s, C ∪ inside C
    have hK : IsCompact K := s.isCompact_biUnion (fun C hCs => by
      rw [← closure_jordan_inside (hJ C hCs)]
      exact (jordan_curve_isSeparating (hJ C hCs)).isBounded_inside.isCompact_closure)
    have hCover : closure U ∪ K = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hxK : x ∈ K
      · exact Or.inr hxK
      · exact Or.inl (subset_closure (hExt.symm ▸ hxK))
    exact noncompact_univ Plane (hCover ▸ (hUk.union hK))
  obtain ⟨D, hDs, t, hts, _, hCS, hDt, _, hcell⟩ :=
    exists_bounded_jordan_component_description_with_holes s hJ hdis p hpC hpin
  exact ⟨D, hDs, t, hts, hDt, hCS, hcompS.symm.trans hcell⟩

end MCWDClassification
