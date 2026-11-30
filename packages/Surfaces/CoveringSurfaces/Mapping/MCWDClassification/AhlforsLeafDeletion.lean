module
public import Schoenflies.Graph.Tree
/-
The connected deletion and one-step counting proofs adapt the existing
Schoenflies.Graph.Tree leaf-deletion/edge-count proofs by dropping the
acyclicity requirement. Original parts: Copyright (c) 2026 Álvaro Begué;
Apache 2.0, as stated in that source and its LICENSE. Original source is
reused read-only; these exported general connected-multigraph statements
are project extensions.
-/

@[expose] public section
noncomputable section
open Set Function
open scoped Graph
namespace MCWDClassification

/-- Deleting an ACTUAL degree-one vertex preserves connectedness even
when the named multigraph has cycles, loops elsewhere, or parallel edges.
Existing leaf-path avoidance and actual Graph.deleteVerts are reused. -/
theorem ahlfors_connected_delete_leaf
    {α β : Type*} (G : Graph α β) [G.Finite] (hG : G.Connected)
    {x : α} (hx : G.IsLeaf x) : (G.deleteVerts {x}).Connected := by
  refine ⟨?_,fun a ha b hb => ?_⟩
  · obtain ⟨e,y,hyx,hl⟩ := hx.exists_isLink
    refine ⟨y,?_⟩
    rw [Graph.vertexSet_deleteVerts]
    exact ⟨hl.right_mem,by simpa using hyx⟩
  · rw [Graph.vertexSet_deleteVerts] at ha hb
    obtain ⟨P,hP⟩ := hG.exists_isPath ha.1 hb.1
    have havoid := hx.path_avoids hP (by simpa using ha.2) (by simpa using hb.2)
    exact ⟨P,hP.isWalk.deleteVerts (fun z hz hzX => havoid (mem_singleton_iff.mp hzX ▸ hz))⟩

/-- One leaf deletion removes exactly ONE actual named edge and ONE
actual vertex. This is the cancellation step of Ahlfors §§13–14; it does
not collapse parallel edges or count a loop as a leaf edge. -/
theorem ahlfors_delete_leaf_exact_counts
    {α β : Type*} (G : Graph α β) [G.Finite] {x : α} (hx : G.IsLeaf x) :
    (G.deleteVerts {x}).vertexSet.ncard + 1 = G.vertexSet.ncard ∧
      (G.deleteVerts {x}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  have hV : (G.deleteVerts {x}).vertexSet.ncard = G.vertexSet.ncard - 1 := by
    rw [Graph.vertexSet_deleteVerts,Set.ncard_sdiff_singleton_of_mem hx.mem_vertexSet]
  have hVpos := (Set.ncard_pos (Graph.finite_vertexSet G)).mpr ⟨x,hx.mem_vertexSet⟩
  obtain ⟨e,he⟩ := Set.ncard_eq_one.mp hx.ncard_incidenceSet
  have heinc : e ∈ G.incidenceSet x := by rw [he];rfl
  have heE := G.incidenceSet_subset_edgeSet x heinc
  have hE : (G.deleteVerts {x}).edgeSet.ncard = G.edgeSet.ncard - 1 := by
    rw [Graph.edgeSet_deleteVerts_singleton,he,Set.ncard_sdiff_singleton_of_mem heE]
  have hEpos := (Set.ncard_pos (Graph.finite_edgeSet G)).mpr ⟨e,heE⟩
  exact ⟨by omega,by omega⟩

/-- In a connected multigraph with an edge every vertex has positive
END-degree, including the one-vertex loop case. -/
theorem ahlfors_connected_degree_pos_of_edge_nonempty
    {α β : Type*} (G : Graph α β) [G.Finite] (hG : G.Connected)
    (hE : G.edgeSet.Nonempty) {x : α} (hx : x ∈ G.vertexSet) : 0 < G.degree x := by
  obtain ⟨e,he⟩ := hE
  obtain ⟨a,b,hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
  by_cases hxa : x = a
  · subst x
    exact Graph.degree_pos_of_inc hl.inc_left
  · obtain ⟨P,hP⟩ := hG.exists_isPath hx hl.left_mem
    obtain ⟨g,_,hinc⟩ := hP.isWalk.exists_inc_source (hP.ne_nil hxa)
    exact Graph.degree_pos_of_inc hinc

/-- The exceptional connected residue with no crosscut edges has exactly
ONE vertex. It must not be discarded as an empty zero-defect core. -/
theorem ahlfors_connected_edgeless_vertex_count
    {α β : Type*} (G : Graph α β) [G.Finite] (hG : G.Connected)
    (hE : G.edgeSet = ∅) : G.vertexSet.ncard = 1 := by
  obtain ⟨x,hx⟩ := hG.nonempty
  have hVpos := (Set.ncard_pos (Graph.finite_vertexSet G)).mpr ⟨x,hx⟩
  have hdeg : G.degree x = 0 := Graph.degree_eq_zero_iff.mpr (fun e he =>
    Set.notMem_empty e (hE ▸ G.incidenceSet_subset_edgeSet x he))
  by_contra hne
  have h2 : 2 ≤ G.vertexSet.ncard := by omega
  have hh := hG.degree_pos h2 hx
  omega
end MCWDClassification