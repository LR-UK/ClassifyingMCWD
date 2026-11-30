module
public import MCWDClassification.BoundedJordanDomainDecomposition
public import MCWDClassification.NestedJordanRegionRemoval

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Schoenflies
namespace MCWDClassification

/-- Apply the existing finite regular-hole closure/frontier proof to any
retained subfamily of disjoint filled Jordan holes. -/
theorem jordan_hole_subfamily_closure_frontier
    {D : Set Plane} (hD : TauCeti.IsJordanCurve D) (t : Finset (Set Plane))
    (hJt : ∀ C ∈ t, TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ t, C ∪ inside C ⊆ inside D)
    (hfilled : ∀ C ∈ t, ∀ E ∈ t, C ≠ E → Disjoint (C ∪ inside C) (E ∪ inside E)) :
    closure (inside D \ ⋃ C ∈ t, C ∪ inside C) =
        (D ∪ inside D) \ ⋃ C ∈ t, inside C ∧
      frontier (inside D \ ⋃ C ∈ t, C ∪ inside C) = D ∪ ⋃ C ∈ t, C := by
  classical
  let I := ↥(t : Set (Set Plane))
  let O : I → Set Plane := fun i => inside i.val
  have hOcl (i : I) : closure (O i) = i.val ∪ inside i.val :=
    closure_jordan_inside (hJt i.val i.property)
  have hOi : ∀ i, IsOpen (O i) :=
    fun i => (jordan_curve_isSeparating (hJt i.val i.property)).isOpen_inside
  have hOS : ∀ i, closure (O i) ⊆ inside D := by
    intro i
    rw [hOcl]
    exact hCS i.val i.property
  have hOreg : ∀ i, interior (closure (O i)) = O i :=
    fun i => interior_closure_jordan_inside (hJt i.val i.property)
  have hOdis : Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) := by
    intro i j hij
    rw [hOcl, hOcl]
    exact hfilled i.val i.property j.val j.property (fun h => hij (Subtype.ext h))
  have hfilledUnion : (⋃ i : I, closure (O i)) = ⋃ C ∈ t, C ∪ inside C := by
    rw [show (⋃ i : I, closure (O i)) = ⋃ i : I, i.val ∪ inside i.val from iUnion_congr hOcl]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
    · intro hx
      obtain ⟨C, hCt, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨C, hCt⟩, hxC⟩
  have hinsideUnion : (⋃ i : I, O i) = ⋃ C ∈ t, inside C := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
    · intro hx
      obtain ⟨C, hCt, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨C, hCt⟩, hxC⟩
  have hfrontUnion : (⋃ i : I, frontier (O i)) = ⋃ C ∈ t, C := by
    have hF (i : I) : frontier (O i) = i.val :=
      (jordan_curve_isSeparating (hJt i.val i.property)).frontier_inside
    rw [show (⋃ i : I, frontier (O i)) = ⋃ i : I, i.val from iUnion_congr hF]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
    · intro hx
      obtain ⟨C, hCt, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨C, hCt⟩, hxC⟩
  have hcellO : (inside D \ ⋃ C ∈ t, C ∪ inside C) = inside D \ ⋃ i : I, closure (O i) := by
    rw [hfilledUnion]
  obtain ⟨hcl, hfr⟩ := finite_regular_hole_closure_frontier
    (jordan_curve_isSeparating (hD)).isOpen_inside O hOi hOS hOreg hOdis
  rw [← hcellO, closure_jordan_inside (hD), hinsideUnion] at hcl
  rw [← hcellO, (jordan_curve_isSeparating (hD)).frontier_inside, hfrontUnion] at hfr
  exact ⟨hcl, hfr⟩

/-- Beardon's hole-filling operation: fill exactly those complementary
Jordan discs contained in the ambient set. The enlarged domain remains
relatively compact inside that set; every retained inner complementary
disc has an actual outside-ambient witness. The initial finite disjoint
Jordan neighbourhood is an explicit input, not manufactured by this lemma. -/
theorem exists_jordan_neighbourhood_with_outside_hole_witnesses
    {U G : Set Plane} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (hUG : closure U ⊆ G)
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    ∃ D ∈ s, ∃ q : Finset (Set Plane), q ⊆ s ∧ D ∉ q ∧
      (∀ C ∈ q, C ∪ inside C ⊆ inside D) ∧
      (∀ C ∈ q, ∀ E ∈ q, C ≠ E → Disjoint (C ∪ inside C) (E ∪ inside E)) ∧
      let R := inside D \ ⋃ C ∈ q, C ∪ inside C
      IsOpen R ∧ IsConnected R ∧ IsCompact (closure R) ∧ U ⊆ R ∧ closure R ⊆ G ∧
      closure R = (D ∪ inside D) \ ⋃ C ∈ q, inside C ∧
      frontier R = D ∪ ⋃ C ∈ q, C ∧
      ∀ C ∈ q, ∃ x ∈ C ∪ inside C, x ∉ G := by
  classical
  obtain ⟨D, hDs, t, hts, hDt, _, hCS, hfilled, hcell, hclU, _, _⟩ :=
    exists_bounded_jordan_domain_decomposition hU hUc hUk s hJ hdis hfront
  let q := t.filter (fun C => ¬ C ∪ inside C ⊆ G)
  have hqt : q ⊆ t := Finset.filter_subset _ _
  have hqs : q ⊆ s := fun _ h => hts (hqt h)
  have hJq : ∀ C ∈ q, TauCeti.IsJordanCurve C := fun C h => hJ C (hqs h)
  have hCSq : ∀ C ∈ q, C ∪ inside C ⊆ inside D := fun C h => hCS C (hqt h)
  have hfilledq : ∀ C ∈ q, ∀ E ∈ q, C ≠ E → Disjoint (C ∪ inside C) (E ∪ inside E) :=
    fun C hC E hE hne => hfilled C (hqt hC) E (hqt hE) hne
  let R := inside D \ ⋃ C ∈ q, C ∪ inside C
  have hUR : U ⊆ R := by
    rw [hcell]
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro h
    obtain ⟨C, hCq, hxC⟩ := mem_iUnion₂.mp h
    exact hx.2 (mem_iUnion₂.mpr ⟨C, hqt hCq, hxC⟩)
  have hd := jordan_curve_isSeparating (hJ D hDs)
  have hclosed : IsClosed (⋃ C ∈ q, C ∪ inside C) :=
    isClosed_biUnion_finset (fun C hC => by
      rw [← closure_jordan_inside (hJq C hC)]
      exact isClosed_closure)
  have hRo : IsOpen R := hd.isOpen_inside.sdiff hclosed
  have hRc : IsConnected R :=
    ⟨hUc.nonempty.mono hUR,
      isPreconnected_sdiff_nested_jordan_interiors q hd.isOpen_inside
        hd.isConnected_inside.isPreconnected hJq hCSq
        (fun C hC E hE hne => hdis C (hqs hC) E (hqs hE) hne)⟩
  obtain ⟨hclR, hfrontR⟩ := jordan_hole_subfamily_closure_frontier (hJ D hDs) q hJq hCSq hfilledq
  have hRk : IsCompact (closure R) :=
    hd.isBounded_inside.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono sdiff_subset)
  have hRG : closure R ⊆ G := by
    intro x hx
    have hxD : x ∈ D ∪ inside D := (hclR ▸ hx).1
    have hxq : x ∉ ⋃ C ∈ q, inside C := (hclR ▸ hx).2
    by_cases hxt : x ∈ ⋃ C ∈ t, inside C
    · obtain ⟨C, hCt, hxC⟩ := mem_iUnion₂.mp hxt
      have hCnq : C ∉ q := fun hCq => hxq (mem_iUnion₂.mpr ⟨C, hCq, hxC⟩)
      have hCG : C ∪ inside C ⊆ G := by
        by_contra hnot
        exact hCnq (Finset.mem_filter.mpr ⟨hCt, hnot⟩)
      exact hCG (Or.inr hxC)
    · exact hUG (hclU.symm ▸ ⟨hxD, hxt⟩)
  refine ⟨D, hDs, q, hqs, fun h => hDt (hqt h), hCSq, hfilledq,
    hRo, hRc, hRk, hUR, hRG, hclR, hfrontR, ?_⟩
  intro C hCq
  exact not_subset.mp (Finset.mem_filter.mp hCq).2

end MCWDClassification
