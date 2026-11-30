module
public import Schoenflies.Graph.Degree
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Actual finite subgraph edge names are the original names retained by
membership, with no renaming or simplegraph quotient. -/
theorem finite_subgraph_edgeFinset_filter_eq
    {α β : Type*} (G H : Graph α β) [G.Finite] [H.Finite] (hle : H ≤ G) :
    G.edgeFinset.filter (fun e => e ∈ E(H)) = H.edgeFinset := by
  classical
  ext e
  simp only [Finset.mem_filter,Graph.mem_edgeFinset]
  exact ⟨fun h => h.2,fun h => ⟨hle.edgeSet_mono h,h⟩⟩

/-- Literal weighted incidence carriers agree with their original-name
presentation in any actual finite retained subgraph. -/
theorem finite_subgraph_incidence_filter_eq
    {α β : Type*} (G H : Graph α β) [G.Finite] [H.Finite] (hle : H ≤ G) (x : α) :
    G.edgeFinset.filter (fun e => H.Inc e x) = H.edgeFinset.filter (fun e => H.Inc e x) := by
  classical
  ext e
  simp only [Finset.mem_filter,Graph.mem_edgeFinset]
  exact ⟨fun h => ⟨h.2.edge_mem,h.2⟩,fun h => ⟨hle.edgeSet_mono h.1,h.2⟩⟩

/-- The actual retained vertex names are the original retained names. -/
theorem finite_subgraph_vertexFinset_filter_eq
    {α β : Type*} (G H : Graph α β) [G.Finite] [H.Finite] (hle : H ≤ G) :
    G.vertexFinset.filter (fun x => x ∈ V(H)) = H.vertexFinset := by
  classical
  ext x
  simp only [Finset.mem_filter,Graph.mem_vertexFinset]
  exact ⟨fun h => h.2,fun h => ⟨hle.vertexSet_mono h,h⟩⟩

/-- Every named edge has at least one endpoint, so nonnegative actual edge
weight is bounded by actual weighted incidences. Loops contribute once to
incidences, twice to degree, and parallel edge names stay distinct. -/
theorem finite_graph_nonnegative_edge_weight_le_incidence_sum
    {α β : Type*} (G : Graph α β) [G.Finite] (w : β → ℝ)
    (hw : ∀ e ∈ E(G),0 ≤ w e) :
    (∑ e ∈ G.edgeFinset,w e) ≤
      ∑ x ∈ G.vertexFinset,∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  have heG := Graph.mem_edgeFinset.mp he
  obtain ⟨x,y,hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
  have hcard : 1 ≤ (G.vertexFinset.filter (fun x => G.Inc e x)).card :=
    Finset.one_le_card.mpr ⟨x,Finset.mem_filter.mpr ⟨Graph.mem_vertexFinset.mpr hxy.left_mem,hxy.inc_left⟩⟩
  have heq : (∑ x ∈ G.vertexFinset,if G.Inc e x then w e else 0) =
      ((G.vertexFinset.filter (fun x => G.Inc e x)).card : ℝ)*w e := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [heq]
  have hc : (1 : ℝ) ≤ (G.vertexFinset.filter (fun x => G.Inc e x)).card := by exact_mod_cast hcard
  nlinarith [hw e heG]

/-- Weights≤1 give an actual incidence weight bounded by native degree.
No looplessness or bipartite normalization is assumed. -/
theorem finite_graph_incidence_weight_le_degree
    {α β : Type*} (G : Graph α β) [G.Finite] (w : β → ℝ)
    (hw : ∀ e ∈ E(G),w e ≤ 1) (x : α) :
    (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e) ≤ (G.degree x : ℝ) := by
  classical
  let A := G.edgeFinset.filter (fun e => G.Inc e x)
  have hA : (A : Set β) = G.incidenceSet x := by
    ext e
    simp only [A,Finset.mem_coe,Finset.mem_filter,Graph.mem_edgeFinset]
    exact ⟨fun h => h.2,fun h => ⟨h.edge_mem,h⟩⟩
  have hsum : (∑ e ∈ A,w e) ≤ (A.card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ A,(1 : ℝ) := Finset.sum_le_sum (fun e he => hw e
        (Graph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1))
      _ = _ := by simp
  have hc : A.card ≤ G.degree x := by
    have hh := G.ncard_incidenceSet_le_degree x
    rw [←hA,Set.ncard_coe_finset] at hh
    exact hh
  exact hsum.trans (by exact_mod_cast hc)

/-- Exact ORIGINAL weight partition into actually removed and retained
named edges. No matching or cancellation budget is assumed. -/
theorem finite_subgraph_edge_weight_partition
    {α β : Type*} (G H : Graph α β) [G.Finite] [H.Finite] (hle : H ≤ G) (w : β → ℝ) :
    (∑ e ∈ G.edgeFinset,w e) =
      (∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e) + (∑ e ∈ H.edgeFinset,w e) := by
  classical
  rw [←finite_subgraph_edgeFinset_filter_eq G H hle]
  simp_rw [Finset.sum_filter]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ E(H) <;> simp [he]

end MCWDClassification
