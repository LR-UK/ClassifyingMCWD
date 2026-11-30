module
public import MCWDClassification.RealChartClosedArcGeometry
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification

/-- Choose an actual closed interval strictly around the chart coordinate,
wholly inside the same open target. This is the ordinary order-neighbourhood
basis theorem, not a compact-arc or Jordan assumption. -/
theorem exists_closed_interval_inside_real_chart
    {K : Type*} [TopologicalSpace K]
    (e : OpenPartialHomeomorph K ℝ) (x : K) (hx : x ∈ e.source) :
    ∃ a b : ℝ, a < e x ∧ e x < b ∧ Icc a b ⊆ e.target := by
  obtain ⟨a,b,_,hnhds,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (e.open_target.mem_nhds (e.map_source hx))
  have hc : e x ∈ Ioo a b := by
    rw [←interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hnhds
  exact ⟨a,b,hc.1,hc.2,hsub⟩

/-- Compactness selects finitely many ACTUAL closed chart-interval arcs
whose relative open interiors cover the SAME Hausdorff compact space.
All chosen endpoints and interval charts are retained explicitly. -/
theorem finite_closed_real_chart_arc_cover
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source) :
    ∃ (s : Finset K) (e : K → OpenPartialHomeomorph K ℝ) (a b : K → ℝ),
      (∀ x, x ∈ (e x).source ∧ a x < e x x ∧ e x x < b x ∧ Icc (a x) (b x) ⊆ (e x).target) ∧
      (∀ x, IsCompact ((e x).symm '' Icc (a x) (b x)) ∧
        IsClosed ((e x).symm '' Icc (a x) (b x)) ∧
        interior ((e x).symm '' Icc (a x) (b x)) = (e x).symm '' Ioo (a x) (b x) ∧
        frontier ((e x).symm '' Icc (a x) (b x)) = {(e x).symm (a x),(e x).symm (b x)} ∧
        (e x).symm (a x) ≠ (e x).symm (b x)) ∧
      (⋃ x ∈ s, (e x).symm '' Ioo (a x) (b x)) = univ ∧
      (⋃ x ∈ s, (e x).symm '' Icc (a x) (b x)) = univ := by
  classical
  choose e hxe using hcharts
  choose a b ha hb hI using fun x => exists_closed_interval_inside_real_chart (e x) x (hxe x)
  let A : K → Set K := fun x => (e x).symm '' Icc (a x) (b x)
  let O : K → Set K := fun x => (e x).symm '' Ioo (a x) (b x)
  have hab (x : K) : a x < b x := (ha x).trans (hb x)
  have hg (x : K) := real_chart_closed_interval_arc_geometry (e x) (a x) (b x) (hab x) (hI x)
  have hxO (x : K) : x ∈ O x := ⟨e x x,⟨ha x,hb x⟩,(e x).left_inv (hxe x)⟩
  have hcover : (univ : Set K) ⊆ ⋃ x, O x := fun x _ => mem_iUnion.mpr ⟨x,hxO x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover O (fun x => (hg x).2.2.1) hcover
  have hOcover : (⋃ x ∈ s, O x) = univ := eq_univ_iff_forall.mpr (fun x => hs (mem_univ x))
  have hAcover : (⋃ x ∈ s, A x) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion₂.mpr ⟨y,hy,(image_mono Ioo_subset_Icc_self) hxy⟩
  refine ⟨s,e,a,b,(fun x => ⟨hxe x,ha x,hb x,hI x⟩),?_,hOcover,hAcover⟩
  intro x
  exact ⟨(hg x).1,(hg x).2.1,(hg x).2.2.2.1,(hg x).2.2.2.2.1,(hg x).2.2.2.2.2⟩
end MCWDClassification
