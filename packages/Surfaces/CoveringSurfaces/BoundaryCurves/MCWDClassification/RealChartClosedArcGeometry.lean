module
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section
open Set Function Metric Topology
noncomputable section
namespace MCWDClassification

/-- A closed real interval wholly inside an actual chart target gives an
actual compact embedded arc. Its relative interior is exactly the open
interval image and its frontier consists of the two actual endpoints. -/
theorem real_chart_closed_interval_arc_geometry
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (e : OpenPartialHomeomorph K ℝ) (a b : ℝ) (hab : a < b)
    (hI : Icc a b ⊆ e.target) :
    IsCompact (e.symm '' Icc a b) ∧ IsClosed (e.symm '' Icc a b) ∧
      IsOpen (e.symm '' Ioo a b) ∧
      interior (e.symm '' Icc a b) = e.symm '' Ioo a b ∧
      frontier (e.symm '' Icc a b) = {e.symm a,e.symm b} ∧ e.symm a ≠ e.symm b := by
  let A : Set K := e.symm '' Icc a b
  let O : Set K := e.symm '' Ioo a b
  have hcompact : IsCompact A := isCompact_Icc.image_of_continuousOn (e.symm.continuousOn.mono hI)
  have hclosed : IsClosed A := hcompact.isClosed
  have hopen : IsOpen O := e.symm.isOpen_image_of_subset_source isOpen_Ioo
    (Ioo_subset_Icc_self.trans hI)
  have hAsource : A ⊆ e.source := by
    rintro x ⟨t,ht,rfl⟩
    exact e.map_target (hI ht)
  have hOsub : O ⊆ A := image_mono Ioo_subset_Icc_self
  have hinterior : interior A = O := by
    apply Subset.antisymm
    · intro x hx
      have hmaps : e '' interior A ⊆ Icc a b := by
        rintro y ⟨z,hz,rfl⟩
        obtain ⟨t,ht,heq⟩ := interior_subset hz
        rw [←heq,e.right_inv (hI ht)]
        exact ht
      have hEO : IsOpen (e '' interior A) :=
        e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hAsource)
      have hex : e x ∈ interior (Icc a b) := interior_maximal hmaps hEO ⟨x,hx,rfl⟩
      rw [interior_Icc] at hex
      exact ⟨e x,hex,e.left_inv (hAsource (interior_subset hx))⟩
    · exact interior_maximal hOsub hopen
  have hfront : frontier A = {e.symm a,e.symm b} := by
    rw [frontier,hclosed.closure_eq,hinterior]
    change (e.symm '' Icc a b) \ (e.symm '' Ioo a b) = _
    rw [←(e.symm.injOn.mono hI).image_sdiff_subset Ioo_subset_Icc_self,
      Icc_sdiff_Ioo_same hab.le]
    simp only [image_pair]
  have hne : e.symm a ≠ e.symm b := by
    intro hh
    exact hab.ne (e.symm.injOn (hI (left_mem_Icc.mpr hab.le))
      (hI (right_mem_Icc.mpr hab.le)) hh)
  exact ⟨hcompact,hclosed,hopen,hinterior,hfront,hne⟩
end MCWDClassification
