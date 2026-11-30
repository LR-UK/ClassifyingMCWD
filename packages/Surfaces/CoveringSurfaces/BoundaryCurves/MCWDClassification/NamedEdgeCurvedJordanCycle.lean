module
public import MCWDClassification.NamedEdgeDegreeTwoCycles
public import Schoenflies.Graph.CycleJordan
public import EremenkosConjecture.JordanBoundaryCompatibility

@[expose] public section
noncomputable section
open Set Schoenflies unitInterval
open scoped Graph

namespace Graph
variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}

/-- A drawn edge has distinct ends, by injectivity of its parametrization.
Parallel edges with the same two distinct ends are allowed. -/
theorem IsDrawing.link_endpoints_ne (hd : G.IsDrawing drawing)
    {e : β} {u v : Plane} (hl : G.IsLink e u v) : u ≠ v := by
  obtain ⟨f, _, hi, _, h0, h1⟩ := hd.edge_isArcBetween hl
  intro he
  have h01 : (0 : ℝ) = 1 := hi zero_mem_I one_mem_I (by rw [h0, h1, he])
  norm_num at h01

/-- A named-edge cycle in a connected degree-two drawing has exactly the
whole actual drawn carrier, without any polygonal replacement. -/
theorem IsDrawing.cycle_edgesCover_eq_pointSet_of_connected_degree_two [G.Finite]
    (hd : G.IsDrawing drawing) (hconn : G.Connected)
    (hdeg : ∀ x ∈ V(G), G.degree x = 2)
    {e : β} {u v : Plane} {D : List β} (hc : G.IsCycleThrough e u v D) :
    edgesCover drawing (e :: D) = pointSet G drawing := by
  have huv := hd.link_endpoints_ne hc.isLink
  obtain ⟨hverts, hedges⟩ := hc.exhausts_of_connected_degree_two huv hconn hdeg
  apply Set.Subset.antisymm
  · apply edgesCover_subset_pointSet
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc.isLink.edge_mem
    · exact hc.isPath.isWalk.edge_mem ha
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨a, _, _, ha, _, hai, _⟩ :=
        hc.exists_two_incident_edges huv (hverts.symm ▸ hx)
      obtain ⟨y, hl⟩ := hai
      exact mem_edgesCover ha (hd.edge_isArcBetween hl).left_mem
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
      exact mem_edgesCover (hedges a ha) hxa

/-- Finite connected degree-two curved drawings are actual Jordan curves.
The cycle, exact carrier identity and Jordan conclusion are all outputs. -/
theorem IsDrawing.exists_spanning_jordan_cycle_of_connected_degree_two [G.Finite]
    (hd : G.IsDrawing drawing) (hconn : G.Connected)
    (hdeg : ∀ x ∈ V(G), G.degree x = 2) :
    ∃ e u v D, G.IsCycleThrough e u v D ∧
      edgesCover drawing (e :: D) = pointSet G drawing ∧
      Schoenflies.IsJordanCurve (edgesCover drawing (e :: D)) := by
  obtain ⟨e, u, v, D, hc⟩ := exists_cycleThrough_of_connected_degree_two hconn hdeg
  exact ⟨e, u, v, D, hc,
    hd.cycle_edgesCover_eq_pointSet_of_connected_degree_two hconn hdeg hc,
    hd.cycle_isJordanCurve hc⟩

/-- The complete curved carrier is Jordan in the original Schoenflies
predicate. Degree counts named edges, including a two-edge parallel cycle. -/
theorem IsDrawing.isJordanCurve_pointSet_of_connected_degree_two [G.Finite]
    (hd : G.IsDrawing drawing) (hconn : G.Connected)
    (hdeg : ∀ x ∈ V(G), G.degree x = 2) :
    Schoenflies.IsJordanCurve (pointSet G drawing) := by
  obtain ⟨_, _, _, _, _, heq, hj⟩ :=
    hd.exists_spanning_jordan_cycle_of_connected_degree_two hconn hdeg
  exact heq ▸ hj

/-- The same exact carrier in the project's circle-homeomorphism Jordan
predicate, using the existing predicate compatibility theorem. -/
theorem IsDrawing.tauCeti_isJordanCurve_pointSet_of_connected_degree_two [G.Finite]
    (hd : G.IsDrawing drawing) (hconn : G.Connected)
    (hdeg : ∀ x ∈ V(G), G.degree x = 2) :
    TauCeti.IsJordanCurve (pointSet G drawing) :=
  EremenkosConjecture.tauCeti_isJordanCurve_of_schoenflies
    (hd.isJordanCurve_pointSet_of_connected_degree_two hconn hdeg)

end Graph
