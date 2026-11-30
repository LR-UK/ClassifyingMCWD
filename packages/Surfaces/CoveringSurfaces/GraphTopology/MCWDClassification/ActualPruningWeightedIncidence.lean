module
public import MCWDClassification.ActualLeafOriginalEdgePairing
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Actual ORIGINAL edge weights seen at deleted vertices are counted at
most twice among the ORIGINAL removed edges. The final graph is the real
fold of vertex deletions; no incidence budget, matching or charge inequality
is assumed. Loops and repeated deletion lists remain valid. -/
theorem actual_pruning_deleted_vertex_incidence_weight_bound {α β : Type*} [DecidableEq α]
    (G : Graph α β) [G.Finite] (L : List α) (w : β → ℝ)
    (hw : ∀ e ∈ E(G),0 ≤ w e) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    (∑ x ∈ L.toFinset,∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e) ≤
      2*(∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e) := by
  classical
  dsimp only
  let H := L.foldl (fun K x => K.deleteVerts {x}) G
  have hHG : H ≤ G := graph_foldl_delete_singletons_le G L
  have hnotH (e : β) (heH : e ∈ E(H)) (x : α) (hxL : x ∈ L) : ¬ G.Inc e x := by
    intro heG
    have heHx : H.Inc e x := (hHG.inc_congr heH).mpr heG
    have hxH : x ∈ V(H) := heHx.vertex_mem
    rw [vertexSet_foldl_delete_singletons] at hxH
    exact hxH.2 hxL
  have hcard (e : β) (he : e ∈ E(G)) : (L.toFinset.filter (fun x => G.Inc e x)).card ≤ 2 := by
    have hfinite : {x | G.Inc e x}.Finite := (Graph.finite_vertexSet G).subset (fun _ h => h.vertex_mem)
    have hsub : ((L.toFinset.filter (fun x => G.Inc e x)) : Set α) ⊆ {x | G.Inc e x} :=
      fun _ h => (Finset.mem_filter.mp h).2
    have hc := Set.ncard_le_ncard hsub hfinite
    simp only [Set.ncard_coe_finset] at hc
    have htwo := G.ncard_inc_add_ncard_isLoopAt he
    omega
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e ∈ G.edgeFinset,if e ∉ E(H) then 2*w e else 0 := by
      apply Finset.sum_le_sum
      intro e he
      have heG : e ∈ E(G) := Graph.mem_edgeFinset.mp he
      by_cases heH : e ∈ E(H)
      · rw [ite_eq_right (not_not.mpr heH)]
        exact le_of_eq (Finset.sum_eq_zero (fun x hx => ite_eq_right (hnotH e heH x (List.mem_toFinset.mp hx))))
      · rw [ite_eq_left heH]
        have heq : (∑ x ∈ L.toFinset,if G.Inc e x then w e else 0) =
            ((L.toFinset.filter (fun x => G.Inc e x)).card : ℝ)*w e := by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard e heG) (hw e heG)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
end MCWDClassification
