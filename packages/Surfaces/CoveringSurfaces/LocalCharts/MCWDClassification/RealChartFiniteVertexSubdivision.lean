module
public import MCWDClassification.FiniteEmbeddedArcVertexSubdivision
public import MCWDClassification.RealChartSubarcGeometry

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Splitting a real-chart patch at ALL actual finite vertices produces
closed embedded subarcs with frontier endpoints in that set and with no
vertex in an interior. Each interval, parameter and carrier is retained. -/
theorem finite_real_chart_subdivision_at_vertices
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (e : OpenPartialHomeomorph K ℝ) (a b : ℝ) (hab : a < b)
    (hI : Icc a b ⊆ e.target) (V : Set K) (hV : V.Finite)
    (h0 : e.symm a ∈ V) (h1 : e.symm b ∈ V) :
    let γ : ℝ → K := fun t => e.symm (a+(b-a)*t)
    ∃ E : Finset (ℝ × ℝ),
      (∀ q ∈ E, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧
        ContinuousOn γ (Icc q.1 q.2) ∧ InjOn γ (Icc q.1 q.2) ∧
        IsCompact (γ '' Icc q.1 q.2) ∧ IsClosed (γ '' Icc q.1 q.2) ∧
        interior (γ '' Icc q.1 q.2) = γ '' Ioo q.1 q.2 ∧
        frontier (γ '' Icc q.1 q.2) = {γ q.1,γ q.2} ∧ γ q.1 ≠ γ q.2 ∧
        γ q.1 ∈ V ∧ γ q.2 ∈ V ∧ Disjoint (interior (γ '' Icc q.1 q.2)) V ∧
        IsPreconnected (interior (γ '' Icc q.1 q.2)) ∧
        closure (interior (γ '' Icc q.1 q.2)) = γ '' Icc q.1 q.2) ∧
      (⋃ q ∈ E, γ '' Icc q.1 q.2) = γ '' Icc 0 1 ∧
      (⋃ q ∈ E, interior (γ '' Icc q.1 q.2)) = (γ '' Icc 0 1) \ V := by
  let γ : ℝ → K := fun t => e.symm (a+(b-a)*t)
  have hp := real_chart_closed_interval_unit_parameterisation e a b hab hI
  have hzero : γ 0 = e.symm a := hp.2.2.1
  have hone : γ 1 = e.symm b := hp.2.2.2.1
  have hg0 : γ 0 ∈ V := by rw [hzero]; exact h0
  have hg1 : γ 1 ∈ V := by rw [hone]; exact h1
  obtain ⟨E,hE,hcover,hopen,_⟩ := finite_embedded_arc_subdivision_at_vertices γ hp.2.1 V hV hg0 hg1
  have hgeom (q) (hq : q ∈ E) := real_chart_unit_subarc_geometry e a b hab hI q.1 q.2
    (hE q hq).1 (hE q hq).2.1 (hE q hq).2.2.1
  refine ⟨E,?_,hcover,?_⟩
  · intro q hq
    have hh := hE q hq
    have hg := hgeom q hq
    have hsub : Icc q.1 q.2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hh.1 hh.2.2.1
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hp.1.mono hsub,hp.2.1.mono hsub,
      hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2.1,
      hh.2.2.2.1,hh.2.2.2.2.1,?_,hg.2.2.2.2.2.1,hg.2.2.2.2.2.2⟩
    rw [hg.2.2.1]
    exact hh.2.2.2.2.2
  · have heq : (⋃ q ∈ E, interior (γ '' Icc q.1 q.2)) = ⋃ q ∈ E, γ '' Ioo q.1 q.2 := by
      apply iUnion_congr
      intro q
      apply iUnion_congr
      intro hq
      exact (hgeom q hq).2.2.1
    exact heq.trans hopen
end MCWDClassification