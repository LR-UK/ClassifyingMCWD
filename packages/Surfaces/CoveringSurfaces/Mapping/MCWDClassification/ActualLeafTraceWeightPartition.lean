module
public import MCWDClassification.AhlforsActualLeafPruning
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section
noncomputable section
open Set Function
open scoped Graph ENNReal BigOperators
namespace MCWDClassification
/-- The actual successive leaf-deletion trace has DISTINCT original
vertices. Neither nodup nor membership is an assumed pruning certificate. -/
theorem leaf_deletion_trace_nodup_and_mem {α β : Type*}
    (G : Graph α β) (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x) :
    L.Nodup ∧ ∀ x ∈ L,x ∈ V(G) := by
  induction L generalizing G with
  | nil => simp
  | cons x L ih =>
      have hx : G.IsLeaf x := by simpa only [List.nil_append,List.foldl_nil] using htrace [] x L rfl
      have htail : ∀ (P : List α) (y : α) (Q : List α),L = P ++ y :: Q →
          (P.foldl (fun K z => K.deleteVerts {z}) (G.deleteVerts {x})).IsLeaf y := by
        intro P y Q hh
        have ht := htrace (x :: P) y Q (by simp only [List.cons_append];rw [hh])
        simpa only [List.foldl_cons] using ht
      obtain ⟨hnd,hmem⟩ := ih (G.deleteVerts {x}) htail
      have hnot : x ∉ L := by
        intro h
        have hh := hmem x h
        rw [Graph.vertexSet_deleteVerts] at hh
        exact hh.2 (mem_singleton x)
      refine ⟨List.Nodup.cons hnot hnd,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h.symm ▸ hx.mem_vertexSet
      · exact (Graph.vertexSet_deleteVerts G {x} ▸ hmem y h).1

/-- Actual remaining vertices after the ORIGINAL deletion list, including
repeated lists before a leaf trace is imposed. No set-partition assumption. -/
theorem vertexSet_foldl_delete_singletons {α β : Type*}
    (G : Graph α β) (L : List α) :
    V(L.foldl (fun K x => K.deleteVerts {x}) G) = V(G) \ {x | x ∈ L} := by
  induction L generalizing G with
  | nil => simp
  | cons x L ih =>
      rw [List.foldl_cons,ih,Graph.vertexSet_deleteVerts]
      ext y
      simp only [mem_sdiff,mem_ofPred_eq,List.mem_cons,mem_singleton_iff,not_or]
      tauto

/-- Exact finite metric-weight partition for the ACTUAL deletion trace.
Deleted and remaining vertex charges add to the ORIGINAL graph total.
This identity is proved from deletion, not supplied as a charge premise. -/
theorem leaf_deletion_trace_weight_partition {α β : Type*} [DecidableEq α]
    (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x)
    (w : α → ℝ≥0∞) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    L.Nodup ∧ (∀ x ∈ L,x ∈ V(G)) ∧
    ∃ hH : H.Finite,
      letI := hH
      H.vertexFinset = G.vertexFinset \ L.toFinset ∧
      Disjoint L.toFinset H.vertexFinset ∧
      G.vertexFinset = L.toFinset ∪ H.vertexFinset ∧
      (∑ x ∈ G.vertexFinset,w x) = (∑ x ∈ L.toFinset,w x)+(∑ x ∈ H.vertexFinset,w x) ∧
      (∑ x ∈ L.toFinset,w x) ≤ ∑ x ∈ G.vertexFinset,w x ∧
      (∑ x ∈ H.vertexFinset,w x) ≤ ∑ x ∈ G.vertexFinset,w x := by
  classical
  obtain ⟨hnd,hmem⟩ := leaf_deletion_trace_nodup_and_mem G L htrace
  have hle : ∀ (J : Graph α β) (M : List α),M.foldl (fun K x => K.deleteVerts {x}) J ≤ J := by
    intro J M
    induction M generalizing J with
    | nil => exact le_rfl
    | cons x M ih => exact (ih (J.deleteVerts {x})).trans Graph.deleteVerts_le
  let H := L.foldl (fun K x => K.deleteVerts {x}) G
  have hH : H.Finite := Graph.Finite.of_le (hle G L)
  let := hH
  have hfin : H.vertexFinset = G.vertexFinset \ L.toFinset := by
    ext x
    rw [Graph.mem_vertexFinset,Finset.mem_sdiff,Graph.mem_vertexFinset,List.mem_toFinset]
    change x ∈ V(L.foldl (fun K y => K.deleteVerts {y}) G) ↔ x ∈ V(G) ∧ x ∉ L
    rw [vertexSet_foldl_delete_singletons]
    rfl
  have hsub : L.toFinset ⊆ G.vertexFinset := fun x hx => Graph.mem_vertexFinset.mpr (hmem x (List.mem_toFinset.mp hx))
  have hdis : Disjoint L.toFinset H.vertexFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hxH
    rw [hfin] at hxH
    exact (Finset.mem_sdiff.mp hxH).2 hx
  have hcover : G.vertexFinset = L.toFinset ∪ H.vertexFinset := by rw [hfin,Finset.union_sdiff_of_subset hsub]
  have heq : (∑ x ∈ G.vertexFinset,w x) = (∑ x ∈ L.toFinset,w x)+(∑ x ∈ H.vertexFinset,w x) := by
    rw [hcover,Finset.sum_union hdis]
  refine ⟨hnd,hmem,hH,hfin,hdis,hcover,heq,?_,?_⟩
  · rw [heq]
    exact le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ _ from bot_le)
  · rw [heq]
    exact le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ _ from bot_le)
end MCWDClassification
