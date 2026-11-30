module
public import MCWDClassification.ClosedArcTwoSectorValence
public import MCWDClassification.RealChartFiniteVertexSectors
public import MCWDClassification.CompactRealChartUnitEndpointSubdivision
public import Mathlib.Data.Finset.Card

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification
attribute [local instance] Classical.propDecidable

/-- Every vertex of an actual real-charted closed-arc cover has exactly
two incident carriers. Both lower and upper bounds are proved from the
constructed two chart sectors, cover, dense interiors, and disjointness. -/
theorem real_chart_closed_arc_cover_vertex_valence_two
    {K : Type*} [TopologicalSpace K] [T1Space K]
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source)
    (F : Finset (Set K)) (V : Finset K)
    (hcover : (⋃ A ∈ F, A) = univ)
    (hgeom : ∀ A ∈ F, IsClosed A ∧ closure (interior A) = A ∧
      Disjoint (interior A) (V : Set K) ∧ frontier A ⊆ (V : Set K))
    (hdis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint (interior A) (interior B)) :
    ∀ v ∈ V, (F.filter (fun A => v ∈ frontier A)).card = 2 := by
  classical
  intro v hv
  obtain ⟨e,he⟩ := hcharts v
  obtain ⟨U,L,R,hU,hvU,hdecomp,hcL,hcR,hnL,hnR,hdL,hdR,hvL,hvR⟩ :=
    exists_two_real_chart_sectors_avoiding_finite_vertices (V : Set K) V.finite_toSet v e he
  obtain ⟨A,hA,B,hB,hne,hiff⟩ := two_incident_carriers_of_two_local_sectors
    F (V : Set K) v hv hcover hgeom hdis U L R hU hvU hdecomp hcL hcR hnL hnR hdL hdR hvL hvR
  have heq : F.filter (fun C => v ∈ frontier C) = {A,B} := by
    ext C
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hC,hvC⟩
      exact (hiff C hC).mp hvC
    · rintro (heqC | heqC)
      · rw [heqC]
        exact ⟨hA,(hiff A hA).mpr (Or.inl rfl)⟩
      · rw [heqC]
        exact ⟨hB,(hiff B hB).mpr (Or.inr rfl)⟩
  rw [heq]
  exact Finset.card_pair hne

/-- A finite ACTUAL embedded-arc subdivision of a compact Hausdorff
real-charted carrier, including every prescribed exceptional point as a
vertex, with endpoint-only incidences and valence exactly two. No finite
subdivision, graph, or Jordan classification is assumed. -/
theorem finite_real_chart_unit_arc_subdivision_valence_two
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
      (∀ v ∈ V, ∃ A ∈ F, v ∈ frontier A) ∧
      ∀ v ∈ V, (F.filter (fun A => v ∈ frontier A)).card = 2 := by
  obtain ⟨V,F,hcover,hW,hcert,hinter,hendpoint⟩ :=
    finite_real_chart_unit_arcs_with_endpoint_only_intersections K hcharts W
  refine ⟨V,F,hcover,hW,hcert,hinter,hendpoint,?_⟩
  apply real_chart_closed_arc_cover_vertex_valence_two hcharts F V hcover
  · intro A hA
    have hh := hcert A hA
    exact ⟨hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩
  · intro A hA B hB hne
    exact (hinter A hA B hB hne).1
end MCWDClassification