module
public import MCWDClassification.NamedMaxDegreeTwoSaturation
@[expose] public section
noncomputable section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G : Graph α β}

/-- The source of a nontrivial FULL named path has degree one. No extra
edge can meet it: the complete edge list and path freshness exclude that.
The looplessness premise is already derived by actual drawing adapters. -/
theorem IsPathGraph.source_degree_eq_one_of_no_loops [G.Finite]
    {u v : α} {P : List β} (hP : G.IsPathGraph u P v) (huv : u ≠ v)
    (hloop : ∀ e,¬ G.IsLoopAt e u) : G.degree u = 1 := by
  rcases hP with ⟨hPath,hEdges,hVerts⟩
  cases hPath with
  | nil => exact (huv rfl).elim
  | @cons u w v e W hl hW hfresh =>
    have hInc : G.incidenceSet u = {e} := by
      ext a
      constructor
      · intro ha
        have ham : a ∈ e :: W := by
          have hm := ha.edge_mem
          rw [hEdges] at hm
          exact hm
        rcases List.mem_cons.mp ham with heq | haW
        · exact mem_singleton_iff.mpr heq
        · exact (hfresh (G.mem_walkVertices_of_mem_covered ⟨a,haW,ha⟩)).elim
      · intro ha
        exact mem_singleton_iff.mp ha ▸ hl.inc_left
    rw [G.degree_eq_ncard_incidenceSet hloop,hInc,Set.ncard_singleton]

/-- The other endpoint of the SAME full named path has degree one too. -/
theorem IsPathGraph.target_degree_eq_one_of_no_loops [G.Finite]
    {u v : α} {P : List β} (hP : G.IsPathGraph u P v) (huv : u ≠ v)
    (hloop : ∀ e,¬ G.IsLoopAt e v) : G.degree v = 1 :=
  hP.reverse.source_degree_eq_one_of_no_loops huv.symm hloop

/-- In a nontrivial loopless full named path, the degree-one vertices are
EXACTLY its two actual endpoints. Internal vertices have two distinct
incident edge names, with no SimpleGraph or parallel-edge quotient. -/
theorem IsPathGraph.degree_eq_one_iff_endpoints [G.Finite]
    {u v x : α} {P : List β} (hP : G.IsPathGraph u P v) (huv : u ≠ v)
    (hloop : ∀ e y,¬ G.IsLoopAt e y) (hx : x ∈ V(G)) :
    G.degree x = 1 ↔ x = u ∨ x = v := by
  constructor
  · intro hdeg
    by_cases hxu : x = u
    · exact Or.inl hxu
    by_cases hxv : x = v
    · exact Or.inr hxv
    obtain ⟨a,b,hab,_,_,hai,hbi⟩ := hP.isPath.exists_two_incident_edges_at_internal_vertex
      (hP.mem_walkVertices hx) hxu hxv
    have hsub : ({a,b} : Set β) ⊆ G.incidenceSet x := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hai,hbi⟩
    have hcard : 2 ≤ (G.incidenceSet x).ncard := by
      simpa [hab] using Set.ncard_le_ncard hsub (G.finite_incidenceSet x)
    have hle := G.ncard_incidenceSet_le_degree x
    omega
  · rintro (heq | heq)
    · rw [heq]
      exact hP.source_degree_eq_one_of_no_loops huv (fun e => hloop e _)
    · rw [heq]
      exact hP.target_degree_eq_one_of_no_loops huv (fun e => hloop e _)

end Graph
