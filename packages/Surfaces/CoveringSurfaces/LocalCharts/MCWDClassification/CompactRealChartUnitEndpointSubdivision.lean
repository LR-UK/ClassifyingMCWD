module
public import MCWDClassification.CompactRealChartEndpointSubdivision
public import MCWDClassification.EmbeddedSubarcUnitParameterisation

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Finite actual unit-parametrised embedded arcs on the SAME compact
real-charted carrier. All prescribed finite exceptional points are retained
as vertices. Distinct deduplicated carriers meet only at vertices; every
vertex is an actual endpoint. The separate valence-two statement is not
assumed or claimed here. -/
theorem finite_real_chart_unit_arcs_with_endpoint_only_intersections
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source)
    (W : Finset K) :
    ∃ (V : Finset K) (F : Finset (Set K)),
      (⋃ A ∈ F, A) = univ ∧ W ⊆ V ∧
      (∀ A ∈ F, IsCompact A ∧ IsClosed A ∧ IsPreconnected (interior A) ∧
        closure (interior A) = A ∧ Disjoint (interior A) (V : Set K) ∧
        frontier A ⊆ (V : Set K) ∧
        ∃ δ : ℝ → K, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
          A = δ '' Icc 0 1 ∧ interior A = δ '' Ioo 0 1 ∧
          frontier A = {δ 0,δ 1} ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        Disjoint (interior A) (interior B) ∧ A ∩ B ⊆ (V : Set K)) ∧
      ∀ v ∈ V, ∃ A ∈ F, v ∈ frontier A := by
  obtain ⟨V,F,hcover,hcert,hinter,hW⟩ :=
    finite_real_chart_subarcs_with_endpoint_only_intersections_containing_vertices K hcharts W
  refine ⟨V,F,hcover,hW,?_,hinter,?_⟩
  · intro A hA
    rcases hcert A hA with ⟨hcmp,hcl,hpre,hdense,hdis,hfront,
      γ,p,q,hpq,hc,hi,himage,hint,hfr,hne,hv0,hv1⟩
    let δ : ℝ → K := fun t => γ (p+(q-p)*t)
    have hp := embedded_interval_unit_parameterisation γ p q hpq hc hi
    have hz : δ 0 = γ p := hp.2.2.1
    have ho : δ 1 = γ q := hp.2.2.2.1
    have hclosed : δ '' Icc 0 1 = γ '' Icc p q := hp.2.2.2.2.1
    have hopen : δ '' Ioo 0 1 = γ '' Ioo p q := hp.2.2.2.2.2
    refine ⟨hcmp,hcl,hpre,hdense,hdis,hfront,δ,hp.1,hp.2.1,
      himage.trans hclosed.symm,hint.trans hopen.symm,?_,?_,?_,?_⟩
    · rw [hz,ho]; exact hfr
    · rw [hz,ho]; exact hne
    · rw [hz]; exact hv0
    · rw [ho]; exact hv1
  · intro v hv
    have hvU : v ∈ ⋃ A ∈ F, A := by rw [hcover]; trivial
    obtain ⟨A,hA,hvA⟩ := mem_iUnion₂.mp hvU
    refine ⟨A,hA,?_⟩
    rw [frontier,(hcert A hA).2.1.closure_eq]
    exact ⟨hvA,fun hvi => disjoint_left.mp (hcert A hA).2.2.2.2.1 hvi hv⟩
end MCWDClassification