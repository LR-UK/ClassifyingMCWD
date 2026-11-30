module
public import MCWDClassification.FiniteJordanComponentDescription

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Retain the actual inner-hole containment and exclusion already proved
by the existing innermost-containing-curve construction. -/
theorem exists_bounded_jordan_component_description_with_holes
    (s : Finset (Set Plane)) (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ E ∈ s, C ≠ E → Disjoint C E)
    (p : Plane) (hp : ∀ C ∈ s, p ∉ C)
    (hpin : ∃ C ∈ s, p ∈ inside C) :
    ∃ D ∈ s, ∃ t : Finset (Set Plane), t ⊆ s ∧ p ∈ inside D ∧
      (∀ C ∈ t, C ∪ inside C ⊆ inside D) ∧ D ∉ t ∧
      (∀ C ∈ t, p ∈ outside C) ∧
      connectedComponentIn (⋃ C ∈ s, C)ᶜ p = inside D \ ⋃ C ∈ t, C ∪ inside C := by
  classical
  obtain ⟨D, hDs, hpD, hmin⟩ := exists_innermost_jordan_curve s hC hdis p hpin
  let t := s.filter (fun C => C ∪ inside C ⊆ inside D)
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hCS : ∀ C ∈ t, C ∪ inside C ⊆ inside D := fun C hCt => (Finset.mem_filter.mp hCt).2
  have hne : ∀ C ∈ t, C ≠ D := by
    intro C hCt heq
    subst C
    obtain ⟨x, hx⟩ := (hC D hDs).isConnected.nonempty
    exact (hCS D hCt (Or.inl hx)).1 hx
  have hpout : ∀ C ∈ t, p ∈ outside C := by
    intro C hCt
    exact outside_inner_curve_of_innermost (hC D hDs) (hC C (hts hCt))
      (hdis D hDs C (hts hCt) (fun heq => hne C hCt heq.symm)) p
      (hp C (hts hCt)) (hmin C (hts hCt)) (hCS C hCt)
  have hcell := connectedComponentIn_finite_jordan_bounded_cell (hC D hDs) t
    (fun C hCt => hC C (hts hCt)) hCS
    (fun C hCt E hEt hCE => hdis C (hts hCt) E (hts hEt) hCE) p hpD hpout
  let U := ⋃ C ∈ s, C
  let V := D ∪ ⋃ C ∈ t, C
  let R := inside D \ ⋃ C ∈ t, C ∪ inside C
  change connectedComponentIn Vᶜ p = R at hcell
  have hVU : V ⊆ U := by
    rintro x (hxD | hx)
    · exact mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨hDs, hxD⟩⟩
    · obtain ⟨C, h⟩ := mem_iUnion.mp hx
      obtain ⟨hCt, hxC⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hts hCt, hxC⟩⟩
  have hpU : p ∈ Uᶜ := by
    intro h
    obtain ⟨C, h⟩ := mem_iUnion.mp h
    obtain ⟨hCs, hpC⟩ := mem_iUnion.mp h
    exact hp C hCs hpC
  have hpV : p ∈ Vᶜ := fun h => hpU (hVU h)
  have hpR : p ∈ R := hcell ▸ mem_connectedComponentIn hpV
  have hcR : IsPreconnected R := hcell ▸ isPreconnected_connectedComponentIn
  have hRU : R ⊆ Uᶜ := by
    intro x hx hxU
    obtain ⟨C, h⟩ := mem_iUnion.mp hxU
    obtain ⟨hCs, hxC⟩ := mem_iUnion.mp h
    by_cases heq : C = D
    · exact hx.1.1 (heq ▸ hxC)
    have hDC := hdis D hDs C hCs (fun h => heq h.symm)
    rcases disjoint_jordan_inside_trichotomy (hC D hDs) (hC C hCs) hDC with h | h | h
    · exact (h hx.1).1 hxC
    · have hCt : C ∈ t := Finset.mem_filter.mpr
        ⟨hCs, closed_jordan_inside_of_inside_subset (hC C hCs) (hC D hDs) hDC.symm h⟩
      exact hx.2 (mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCt, Or.inl hxC⟩⟩)
    · exact disjoint_left.mp
        (disjoint_closed_jordan_of_disjoint_inside (hC D hDs) (hC C hCs) hDC h)
        (Or.inr hx.1) (Or.inl hxC)
  refine ⟨D, hDs, t, hts, hpD, hCS, (fun h => hne D h rfl), hpout, Subset.antisymm ?_ ?_⟩
  · have hsub := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpU)
      ((connectedComponentIn_subset Uᶜ p).trans (compl_subset_compl.mpr hVU))
    rwa [hcell] at hsub
  · exact hcR.subset_connectedComponentIn hpR hRU

end MCWDClassification
