module
public import MCWDClassification.NamedMaxDegreeTwoCycles
public import MCWDClassification.NamedMaxDegreeTwoPaths

@[expose] public section
noncomputable section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G : Graph α β}

/-- A finite connected named multigraph with degree at most two is an
edgeless singleton, a full nontrivial path, or a full named cycle. Actual
edge names and the path/cycle order are retained. A loop is a one-edge
cycle; two parallel edges remain a two-edge cycle. No path/cycle or
acyclicity conclusion is assumed. This is a PRIMAL graph classification,
not a dual cut-piece graph or an Euler identity. -/
theorem exists_singleton_or_path_or_cycle_of_connected_degree_le_two [G.Finite]
    (hconn : G.Connected) (hdeg : ∀ x ∈ V(G),G.degree x ≤ 2) :
    (∃ u,V(G) = {u} ∧ E(G) = ∅) ∨
    (∃ u v P,u ≠ v ∧ G.IsPathGraph u P v) ∨
    ∃ e u v D,G.IsCycleThrough e u v D ∧
      V(G) = G.walkVertices u D ∧ E(G) = {a | a ∈ e :: D} := by
  classical
  by_cases hac : G.IsAcyclic
  · obtain ⟨a,ha⟩ := hconn.nonempty
    obtain ⟨u,v,P,hP,hlong⟩ := exists_longest_path ha
    have hfull := hac.longest_path_is_spanning_of_degree_le_two hconn hdeg hP hlong
    by_cases hnil : P = []
    · left
      subst P
      refine ⟨u,?_,?_⟩
      · simpa only [walkVertices_nil] using hfull.vertexSet_eq
      · simpa only [List.not_mem_nil,Set.ofPred_false] using hfull.edgeSet_eq
    · right;left
      exact ⟨u,v,P,fun h => hnil (hP.eq_nil_of_endpoints_eq h),hfull⟩
  · have hex : ∃ e,G.LiesOnCycle e := by
      by_contra hnone
      apply hac
      intro e _ hc
      exact hnone ⟨e,hc⟩
    obtain ⟨e,u,v,D,hc⟩ := hex
    obtain ⟨hverts,hedges⟩ := hc.exhausts_of_connected_degree_le_two hconn hdeg
    exact Or.inr (Or.inr ⟨e,u,v,D,hc,hverts.symm,hedges⟩)

end Graph

