module
public import MCWDClassification.NestedJordanRegionRemoval

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- A point outside every curve in a finite disjoint Jordan family belongs
to the component obtained by removing all closed interiors. -/
theorem connectedComponentIn_finite_jordan_exterior
    (s : Finset (Set Plane)) (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (p : Plane) (hp : ∀ C ∈ s, p ∈ outside C) :
    connectedComponentIn (⋃ C ∈ s, C)ᶜ p = (⋃ C ∈ s, C ∪ inside C)ᶜ := by
  let U := ⋃ C ∈ s, C
  let K := ⋃ C ∈ s, C ∪ inside C
  have hUK : U ⊆ K := by
    intro x hx
    obtain ⟨C, h⟩ := mem_iUnion.mp hx
    obtain ⟨hCs, hxC⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCs, Or.inl hxC⟩⟩
  have hout : ∀ x, (∀ C ∈ s, x ∈ outside C) → x ∈ Kᶜ := by
    intro x hxo hx
    obtain ⟨C, h⟩ := mem_iUnion.mp hx
    obtain ⟨hCs, hxC⟩ := mem_iUnion.mp h
    rcases hxC with hxC | hxI
    · exact (hxo C hCs).1 hxC
    · exact disjoint_left.mp disjoint_inside_outside hxI (hxo C hCs)
  have hpK : p ∈ Kᶜ := hout p hp
  have hKU : Kᶜ ⊆ Uᶜ := compl_subset_compl.mpr hUK
  have hcK : IsPreconnected Kᶜ := by
    simpa only [K, compl_eq_univ_sdiff] using isPreconnected_sdiff_nested_jordan_interiors s
      isOpen_univ isPreconnected_univ hC (fun _ _ => subset_univ _) hdis
  apply Subset.antisymm
  · intro x hx
    apply hout x
    intro C hCs
    have hsub : connectedComponentIn Uᶜ p ⊆ Cᶜ := by
      intro y hy hyC
      exact connectedComponentIn_subset Uᶜ p hy
        (mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCs, hyC⟩⟩)
    have hcomp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hKU hpK)) hsub
    rw [(jordan_curve_isSeparating (hC C hCs)).connectedComponentIn_eq_outside (hp C hCs)] at hcomp
    exact hcomp hx
  · exact hcK.subset_connectedComponentIn hpK hKU

end MCWDClassification
