module
public import MCWDClassification.HalfLineClosedArcUnitParameterisation
public import MCWDClassification.CompactRealChartClosedArcCover
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- A real OR endpoint half-line chart supplies a literal closed embedded
unit arc and an actual open neighbourhood inside it. Its regular Ioo image
is open, even though a true carrier endpoint can lie in ambient interior
of the closed carrier. -/
theorem exists_closed_embedded_arc_patch_of_real_or_halfline_chart
    {K : Type*} [TopologicalSpace K] [T2Space K] (x : K)
    (hchart : (∃ e : OpenPartialHomeomorph K ℝ,x ∈ e.source) ∨
      (∃ e : OpenPartialHomeomorph K NNReal,x ∈ e.source ∧ e x = 0)) :
    ∃ (γ : ℝ → K) (N : Set K),ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      IsOpen (γ '' Ioo 0 1) ∧ IsOpen N ∧ x ∈ N ∧ N ⊆ γ '' Icc 0 1 := by
  rcases hchart with ⟨e,hxe⟩ | ⟨e,hxe,he0⟩
  · obtain ⟨a,b,ha,hb,hI⟩ := exists_closed_interval_inside_real_chart e x hxe
    have hab := ha.trans hb
    obtain ⟨hgc,hgi,_,_,hgcc,hgoo⟩ := real_chart_closed_interval_unit_parameterisation e a b hab hI
    obtain ⟨_,_,hNo,_,_,_⟩ := real_chart_closed_interval_arc_geometry e a b hab hI
    refine ⟨(fun t => e.symm (a+(b-a)*t)),e.symm '' Ioo a b,hgc,hgi,?_,hNo,?_,?_⟩
    · rw [hgoo]
      exact hNo
    · exact ⟨e x,⟨ha,hb⟩,e.left_inv hxe⟩
    · rw [hgcc]
      exact image_mono Ioo_subset_Icc_self
  · obtain ⟨b,hb,hI⟩ := exists_halfline_chart_initial_interval e hxe he0
    obtain ⟨γ,hgc,hgi,_,_,hgcc,hgoo⟩ := halfline_chart_closed_arc_unit_parameterisation e b hb hI
    obtain ⟨_,_,hOo,_,_,_,_,hNo,hN0,hNsub,_⟩ := halfline_chart_initial_arc_patch_geometry e b hb hI
    refine ⟨γ,e.symm '' Iio b,hgc,hgi,?_,hNo,?_,?_⟩
    · rw [hgoo]
      exact hOo
    · have hx0 : e.symm 0 = x := by rw [←he0,e.left_inv hxe]
      exact hx0 ▸ hN0
    · rw [hgcc]
      exact hNsub

/-- Compactness selects finitely many ACTUAL parameterized closed arc
patches on a carrier WITH finite endpoint charts as well as interior real
charts. The union is exactly the original space; no finite arc family is
assumed as input. Boundary-aware deduplication is a separate next step. -/
theorem finite_closed_embedded_arc_cover_of_real_or_halfline_charts
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hcharts : ∀ x : K,(∃ e : OpenPartialHomeomorph K ℝ,x ∈ e.source) ∨
      (∃ e : OpenPartialHomeomorph K NNReal,x ∈ e.source ∧ e x = 0)) :
    ∃ (s : Finset K) (γ : K → ℝ → K) (N : K → Set K),
      (∀ x,ContinuousOn (γ x) (Icc 0 1) ∧ InjOn (γ x) (Icc 0 1) ∧
        IsOpen (γ x '' Ioo 0 1) ∧ IsOpen (N x) ∧ x ∈ N x ∧ N x ⊆ γ x '' Icc 0 1) ∧
      (⋃ x ∈ s,N x) = univ ∧ (⋃ x ∈ s,γ x '' Icc 0 1) = univ := by
  classical
  choose γ N hlocal using fun x => exists_closed_embedded_arc_patch_of_real_or_halfline_chart x (hcharts x)
  have hcover : (univ : Set K) ⊆ ⋃ x,N x := fun x _ => mem_iUnion.mpr ⟨x,(hlocal x).2.2.2.2.1⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover N (fun x => (hlocal x).2.2.2.1) hcover
  have hNcover : (⋃ x ∈ s,N x) = univ := eq_univ_iff_forall.mpr (fun x => hs (mem_univ x))
  refine ⟨s,γ,N,hlocal,hNcover,?_⟩
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion₂.mpr ⟨y,hy,(hlocal y).2.2.2.2.2 hxy⟩
end MCWDClassification
