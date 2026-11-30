module
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.DenselyOrdered
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- The OPEN EDGE of a closed interval chart, with its own frontier, for
both real and nonnegative-real models. Unlike ambient interior of the
closed carrier, it excludes a genuine half-line endpoint. -/
theorem ordered_chart_closed_arc_open_edge_geometry
    {K M : Type*} [TopologicalSpace K] [T2Space K]
    [ConditionallyCompleteLinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [DenselyOrdered M] [CompactIccSpace M]
    (e : OpenPartialHomeomorph K M) (a b : M) (hab : a < b)
    (hI : Icc a b ⊆ e.target) :
    IsCompact (e.symm '' Icc a b) ∧ IsClosed (e.symm '' Icc a b) ∧
      IsOpen (e.symm '' Ioo a b) ∧ IsPreconnected (e.symm '' Ioo a b) ∧
      closure (e.symm '' Ioo a b) = e.symm '' Icc a b ∧
      frontier (e.symm '' Ioo a b) = {e.symm a,e.symm b} ∧ e.symm a ≠ e.symm b := by
  let A := e.symm '' Icc a b
  let O := e.symm '' Ioo a b
  have hK : IsCompact A := isCompact_Icc.image_of_continuousOn (e.symm.continuousOn.mono hI)
  have hclosed : IsClosed A := hK.isClosed
  have hopen : IsOpen O := e.symm.isOpen_image_of_subset_source isOpen_Ioo
    (Ioo_subset_Icc_self.trans hI)
  have hconn : IsPreconnected O := isPreconnected_Ioo.image e.symm
    (e.symm.continuousOn.mono (Ioo_subset_Icc_self.trans hI))
  have hdense : closure O = A := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono Ioo_subset_Icc_self) hclosed
    · have hc : ContinuousOn e.symm (closure (Ioo a b)) := by
        rw [closure_Ioo hab.ne]
        exact e.symm.continuousOn.mono hI
      simpa only [closure_Ioo hab.ne] using hc.image_closure
  have hfront : frontier O = {e.symm a,e.symm b} := by
    rw [frontier,hdense,hopen.interior_eq]
    change (e.symm '' Icc a b) \ (e.symm '' Ioo a b) = _
    rw [←(e.symm.injOn.mono hI).image_sdiff_subset Ioo_subset_Icc_self,
      Icc_sdiff_Ioo_same hab.le]
    simp only [image_pair]
  have hne : e.symm a ≠ e.symm b := by
    intro he
    exact hab.ne (e.symm.injOn (hI (left_mem_Icc.mpr hab.le))
      (hI (right_mem_Icc.mpr hab.le)) he)
  exact ⟨hK,hclosed,hopen,hconn,hdense,hfront,hne⟩
end MCWDClassification
