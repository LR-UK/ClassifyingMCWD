module
public import MCWDClassification.BoundedJordanDomainCell
public import MCWDClassification.JordanHoleFrontierDisjointness
public import MCWDClassification.FiniteRegularHoleBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Schoenflies
namespace MCWDClassification

/-- Exact outer/inner indexing and actual closure identity for a bounded
connected Jordan-bordered domain. The filled inner holes are disjoint,
all lie strictly inside the outer curve, and every original boundary
curve occurs exactly once. These identities are proved conclusions. -/
theorem exists_bounded_jordan_domain_decomposition
    {U : Set Plane} (hU : IsOpen U) (hUc : IsConnected U) (hUk : IsCompact (closure U))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    ∃ D ∈ s, ∃ t : Finset (Set Plane), t ⊆ s ∧ D ∉ t ∧ s = insert D t ∧
      (∀ C ∈ t, C ∪ inside C ⊆ inside D) ∧
      (∀ C ∈ t, ∀ E ∈ t, C ≠ E → Disjoint (C ∪ inside C) (E ∪ inside E)) ∧
      U = inside D \ ⋃ C ∈ t, C ∪ inside C ∧
      closure U = (D ∪ inside D) \ ⋃ C ∈ t, inside C ∧
      frontier U = D ∪ ⋃ C ∈ t, C ∧ s.card = t.card + 1 := by
  classical
  obtain ⟨D, hDs, t, hts, hDt, hCS, hcell⟩ :=
    exists_bounded_jordan_domain_cell hU hUc hUk s hJ hdis hfront
  have hJt : ∀ C ∈ t, TauCeti.IsJordanCurve C := fun C hCt => hJ C (hts hCt)
  have hdist : ∀ C ∈ t, ∀ E ∈ t, C ≠ E → Disjoint C E :=
    fun C hCt E hEt hCE => hdis C (hts hCt) E (hts hEt) hCE
  have hfrontt : ∀ C ∈ t, C ⊆ frontier U := by
    intro C hCt x hx
    rw [hfront]
    exact mem_iUnion₂.mpr ⟨C, hts hCt, hx⟩
  have hfilled := jordan_filled_holes_disjoint_of_cell t hJt hdist hfrontt hcell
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
  have hcellO : U = inside D \ ⋃ i : I, closure (O i) := by
    rw [hfilledUnion]
    exact hcell
  obtain ⟨hcl, hfr⟩ := finite_regular_hole_closure_frontier
    (jordan_curve_isSeparating (hJ D hDs)).isOpen_inside O hOi hOS hOreg hOdis
  rw [← hcellO, closure_jordan_inside (hJ D hDs), hinsideUnion] at hcl
  rw [← hcellO, (jordan_curve_isSeparating (hJ D hDs)).frontier_inside, hfrontUnion] at hfr
  have hst : s = insert D t := by
    apply Finset.Subset.antisymm
    · intro C hCs
      by_cases hCD : C = D
      · subst C
        exact Finset.mem_insert_self _ _
      obtain ⟨x, hxC⟩ := (hJ C hCs).isConnected.nonempty
      have hxFr : x ∈ frontier U := by rw [hfront]; exact mem_iUnion₂.mpr ⟨C, hCs, hxC⟩
      rw [hfr] at hxFr
      rcases hxFr with hxD | hxT
      · exact False.elim (disjoint_left.mp (hdis C hCs D hDs hCD) hxC hxD)
      · obtain ⟨E, hEt, hxE⟩ := mem_iUnion₂.mp hxT
        by_cases hCE : C = E
        · subst C
          exact Finset.mem_insert_of_mem hEt
        · exact False.elim (disjoint_left.mp (hdis C hCs E (hts hEt) hCE) hxC hxE)
    · exact Finset.insert_subset_iff.mpr ⟨hDs, hts⟩
  refine ⟨D, hDs, t, hts, hDt, hst, hCS, hfilled, hcell, hcl, hfr, ?_⟩
  rw [hst, Finset.card_insert_of_notMem hDt]

end MCWDClassification
