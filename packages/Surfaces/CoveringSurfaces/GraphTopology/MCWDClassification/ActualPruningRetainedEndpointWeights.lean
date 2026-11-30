module
public import MCWDClassification.ActualPruningWeightedIncidence

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- The ACTUAL iterated singleton deletion retains exactly the original
links with neither endpoint deleted. Parallel names and loops stay literal. -/
theorem graph_foldl_delete_singletons_isLink {α β : Type*}
    (G : Graph α β) (L : List α) (e : β) (x y : α) :
    (L.foldl (fun K v => K.deleteVerts {v}) G).IsLink e x y ↔
      G.IsLink e x y ∧ x ∉ L ∧ y ∉ L := by
  induction L generalizing G with
  | nil => simp
  | cons v L ih =>
    rw [List.foldl_cons,ih,Graph.deleteVerts_isLink]
    simp only [mem_singleton_iff,List.mem_cons,not_or]
    tauto

/-- Every ORIGINAL removed edge has at most ONE retained endpoint. This
is a proved property of the actual vertex-deletion fold, not an incidence
budget. It is valid for parallel edges and loops as well. -/
theorem actual_pruning_removed_edge_retained_endpoint_unique {α β : Type*}
    (G : Graph α β) (L : List α) {e : β}
    (he : e ∉ E(L.foldl (fun K v => K.deleteVerts {v}) G))
    {x y : α}
    (hx : x ∈ V(L.foldl (fun K v => K.deleteVerts {v}) G))
    (hy : y ∈ V(L.foldl (fun K v => K.deleteVerts {v}) G))
    (hex : G.Inc e x) (hey : G.Inc e y) : x = y := by
  by_contra hxy
  obtain ⟨z,hxz⟩ := hex
  have hyz : y = z := (hey.eq_or_eq_of_isLink hxz).resolve_left (Ne.symm hxy)
  subst y
  have hxnot : x ∉ L := (vertexSet_foldl_delete_singletons G L ▸ hx).2
  have hznot : z ∉ L := (vertexSet_foldl_delete_singletons G L ▸ hy).2
  exact he ((graph_foldl_delete_singletons_isLink G L e x z).mpr ⟨hxz,hxnot,hznot⟩).edge_mem

/-- Weighted ORIGINAL removed incidences at retained core vertices sum to
at most the ORIGINAL removed-edge weight. Each edge has at most one such
endpoint, derived above; no charge bound is an assumed premise. -/
theorem actual_pruning_retained_vertex_removed_weight_bound {α β : Type*}
    (G : Graph α β) [G.Finite] (L : List α) (w : β → ℝ)
    (hw : ∀ e ∈ E(G),0 ≤ w e) :
    let H := L.foldl (fun K v => K.deleteVerts {v}) G
    (∑ x ∈ G.vertexFinset.filter (fun x => x ∈ V(H)),
      ∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H) ∧ G.Inc e x),w e) ≤
      ∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e := by
  classical
  dsimp only
  let H := L.foldl (fun K v => K.deleteVerts {v}) G
  let S := G.vertexFinset.filter (fun x => x ∈ V(H))
  have hcard (e : β) (he : e ∉ E(H)) : (S.filter (fun x => G.Inc e x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hxS := (Finset.mem_filter.mp hx).1
    have hyS := (Finset.mem_filter.mp hy).1
    exact actual_pruning_removed_edge_retained_endpoint_unique G L he
      (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hyS).2
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  change (∑ x ∈ S,∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H) ∧ G.Inc e x),w e) ≤
    ∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  have heG : e ∈ E(G) := Graph.mem_edgeFinset.mp he
  by_cases heH : e ∈ E(H)
  · simp [heH]
  · simp only [heH,not_false_eq_true,true_and,ite_true]
    have heq : (∑ x ∈ S,if G.Inc e x then w e else 0) =
        ((S.filter (fun x => G.Inc e x)).card : ℝ)*w e := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [heq]
    have hc : ((S.filter (fun x => G.Inc e x)).card : ℝ) ≤ 1 := by exact_mod_cast hcard e heH
    nlinarith [hw e heG]

end MCWDClassification
