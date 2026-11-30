module
public import MCWDClassification.AmbientHalfPlaneClosureCharts
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Boundary coordinates construct an actual real-line atlas on the
frontier subtype. The frontier is the geometric boundary of the given
domain, rather than the auxiliary chart-circle family. -/
theorem exists_chartedSpace_frontier_of_boundary_halfplane_coordinates
    {X : Type*} [TopologicalSpace X] (S : Set X)
    (hboundary : ∀ p ∈ frontier S,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) :
    Nonempty (ChartedSpace ℝ (frontier S)) := by
  classical
  have hcharts : ∀ p : frontier S,
      ∃ c : OpenPartialHomeomorph (frontier S) ℝ, p ∈ c.source := by
    intro p
    obtain ⟨e, hpe, he⟩ := hboundary p p.property
    exact real_chart_on_subtype_of_axis_coordinate e (frontier S) p hpe
      (fun x hx => (closure_frontier_of_local_right_halfplane e S he x hx).2)
  choose c hc using hcharts
  exact ⟨{
    atlas := range c
    chartAt := c
    mem_chart_source := hc
    chart_mem_atlas := fun p => mem_range_self p }⟩

/-- Compactness and the actual real boundary atlas imply finitely many
actual connected boundary components. No equality with the number of
auxiliary circles is used. -/
theorem finite_frontier_components_of_compact_closure_halfplane_coordinates
    {X : Type*} [TopologicalSpace X] (S : Set X) (hcompact : IsCompact (closure S))
    (hboundary : ∀ p ∈ frontier S,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) :
    Finite (ConnectedComponents (frontier S)) := by
  let : ChartedSpace ℝ (frontier S) :=
    Classical.choice (exists_chartedSpace_frontier_of_boundary_halfplane_coordinates S hboundary)
  let : LocallyConnectedSpace (frontier S) := ChartedSpace.locallyConnectedSpace ℝ (frontier S)
  have hfc : IsCompact (frontier S) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier S) := isCompact_iff_compactSpace.mp hfc
  infer_instance

#print axioms exists_chartedSpace_frontier_of_boundary_halfplane_coordinates
#print axioms finite_frontier_components_of_compact_closure_halfplane_coordinates
end MCWDClassification
