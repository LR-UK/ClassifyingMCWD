module
public import MCWDClassification.NestedJordanRegionRemoval

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Inside an outer Jordan boundary, a point outside all the inner curves
lies in the region obtained by removing their closed interiors. -/
theorem connectedComponentIn_finite_jordan_bounded_cell
    {D : Set Plane} (hD : TauCeti.IsJordanCurve D)
    (s : Finset (Set Plane)) (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ s, C ∪ inside C ⊆ inside D)
    (hdis : ∀ C ∈ s, ∀ E ∈ s, C ≠ E → Disjoint C E)
    (p : Plane) (hpD : p ∈ inside D) (hp : ∀ C ∈ s, p ∈ outside C) :
    connectedComponentIn (D ∪ ⋃ C ∈ s, C)ᶜ p =
      inside D \ ⋃ C ∈ s, C ∪ inside C := by
  let U := D ∪ ⋃ C ∈ s, C
  let K := ⋃ C ∈ s, C ∪ inside C
  let R := inside D \ K
  have hd := jordan_curve_isSeparating hD
  have hout : ∀ x, (∀ C ∈ s, x ∈ outside C) → x ∉ K := by
    intro x hxo hx
    obtain ⟨C, h⟩ := mem_iUnion.mp hx
    obtain ⟨hCs, hxC⟩ := mem_iUnion.mp h
    rcases hxC with hxC | hxI
    · exact (hxo C hCs).1 hxC
    · exact disjoint_left.mp disjoint_inside_outside hxI (hxo C hCs)
  have hpR : p ∈ R := ⟨hpD, hout p hp⟩
  have hRU : R ⊆ Uᶜ := by
    intro x hx hxU
    rcases hxU with hxD | hxC
    · exact hx.1.1 hxD
    · obtain ⟨C, h⟩ := mem_iUnion.mp hxC
      obtain ⟨hCs, hxC⟩ := mem_iUnion.mp h
      exact hx.2 (mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCs, Or.inl hxC⟩⟩)
  have hcR : IsPreconnected R := isPreconnected_sdiff_nested_jordan_interiors s
    hd.isOpen_inside hd.isConnected_inside.isPreconnected hC hCS hdis
  have hpU : p ∈ Uᶜ := hRU hpR
  have hpcomp : p ∈ connectedComponentIn Uᶜ p := mem_connectedComponentIn hpU
  apply Subset.antisymm
  · intro x hx
    refine ⟨?_, hout x ?_⟩
    · have hsub : connectedComponentIn Uᶜ p ⊆ Dᶜ := by
        intro y hy hyD
        exact connectedComponentIn_subset Uᶜ p hy (Or.inl hyD)
      have hcomp := isPreconnected_connectedComponentIn.subset_connectedComponentIn hpcomp hsub
      rw [hd.connectedComponentIn_eq_inside hpD] at hcomp
      exact hcomp hx
    · intro C hCs
      have hsub : connectedComponentIn Uᶜ p ⊆ Cᶜ := by
        intro y hy hyC
        exact connectedComponentIn_subset Uᶜ p hy
          (Or.inr (mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCs, hyC⟩⟩))
      have hcomp := isPreconnected_connectedComponentIn.subset_connectedComponentIn hpcomp hsub
      rw [(jordan_curve_isSeparating (hC C hCs)).connectedComponentIn_eq_outside (hp C hCs)] at hcomp
      exact hcomp hx
  · exact hcR.subset_connectedComponentIn hpR hRU

end MCWDClassification
