module
public import MCWDClassification.ComponentHalfPlaneClosureGerm
public import MCWDClassification.CommonAxisSideAlignment
public import MCWDClassification.JordanCurveAxisCharts
@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace MCWDClassification

/-- Two actual components approaching the SAME occupied local half-plane
boundary point are equal. The local geometry comes from the original
chart, not from an equality of components supplied as an input. -/
theorem components_eq_of_common_closure_local_halfplane
    {F : Set ℂ} (hF : IsOpen F) (x y : ℂ)
    (e : OpenPartialHomeomorph ℂ ℂ) {p : ℂ} (hp : p ∈ e.source)
    (hside : ∀ w ∈ e.source,w ∈ F ↔ (e w).re < 0)
    (hpx : p ∈ closure (connectedComponentIn F x))
    (hpy : p ∈ closure (connectedComponentIn F y)) :
    connectedComponentIn F x = connectedComponentIn F y := by
  have hg := component_closure_germ_of_local_open_halfplane y e hp hside hpy
  obtain ⟨V,hV,hVo,hpV⟩ := _root_.mem_nhds_iff.mp hg
  obtain ⟨w,hwV,hwX⟩ := mem_closure_iff.mp hpx V hVo hpV
  have hwY : w ∈ closure (connectedComponentIn F y) :=
    (hV hwV).mpr (subset_closure (connectedComponentIn_subset F x hwX))
  obtain ⟨v,hvX,hvY⟩ := mem_closure_iff.mp hwY (connectedComponentIn F x)
    hF.connectedComponentIn hwX
  exact (connectedComponentIn_eq hvX).trans (connectedComponentIn_eq hvY).symm

/-- At an ACTUAL finite-Jordan target boundary point away from a closed
cut P, only ONE cut-domain component can approach. The occupied half-plane
chart and its restriction away from P are DERIVED from the original domain.
No source atlas, local uniqueness or nonseparation conclusion is assumed. -/
theorem cut_components_eq_of_common_frontier_off_closed_cut
    {Ω P : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hP : IsClosed P)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {p : ℂ} (hp : p ∈ frontier Ω) (hpP : p ∉ P) (x y : ℂ)
    (hpx : p ∈ frontier (connectedComponentIn (Ω \ P) x))
    (hpy : p ∈ frontier (connectedComponentIn (Ω \ P) y)) :
    connectedComponentIn (Ω \ P) x = connectedComponentIn (Ω \ P) y := by
  obtain ⟨q,hpq,hq0,hqa⟩ := exists_finite_jordan_family_axis_coordinate
    s hJ hdis (hfront ▸ hp)
  have haxis : ∀ w ∈ q.source,w ∈ frontier Ω ↔ (q w).re = 0 := by
    intro w hw
    rw [hfront]
    exact hqa w hw
  have hext : p ∉ interior (closure Ω) := by
    rw [interior_closure_eq_of_finite_jordan_frontier hΩ hΩc s hJ hdis hfront]
    simpa only [hΩ.interior_eq] using hp.2
  obtain ⟨V,hV,hpV,hVq,hside⟩ := exists_one_sided_neighbourhood_of_frontier_axis
    hΩ q p hpq (by rw [hq0];rfl) haxis hext
  let e := q.restr (V ∩ Pᶜ)
  have hVp : IsOpen (V ∩ Pᶜ) := hV.inter hP.isOpen_compl
  have hpe : p ∈ e.source := by
    rw [q.restr_source' _ hVp]
    exact ⟨hpq,hpV,hpP⟩
  have hF : IsOpen (Ω \ P) := hΩ.sdiff hP
  rcases hside with hleft | hright
  · apply components_eq_of_common_closure_local_halfplane hF x y e hpe
      (hpx := frontier_subset_closure hpx) (hpy := frontier_subset_closure hpy)
    intro w hw
    rw [q.restr_source' _ hVp] at hw
    change (w ∈ Ω ∧ w ∉ P) ↔ (q w).re < 0
    exact (and_iff_left hw.2.2).trans (hleft w hw.2.1)
  · let d := e.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph
    have hpd : p ∈ d.source := ⟨hpe,mem_univ _⟩
    apply components_eq_of_common_closure_local_halfplane hF x y d hpd
      (hpx := frontier_subset_closure hpx) (hpy := frontier_subset_closure hpy)
    intro w hw
    have hwe : w ∈ e.source := hw.1
    rw [q.restr_source' _ hVp] at hwe
    change (w ∈ Ω ∧ w ∉ P) ↔ (-(q w)).re < 0
    rw [Complex.neg_re,neg_lt_zero]
    exact (and_iff_left hwe.2.2).trans (hright w hwe.2.1)

end MCWDClassification

