module
public import MCWDClassification.AhlforsActualLeafPruning
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Function
open scoped Graph
namespace MCWDClassification

/-- The terminal connected no-leaf residue is either an EDGELESS
SINGLETON or has end-degree at leasttwo everywhere. A loop contributes two
and survives; parallel edge names are never identified. -/
theorem ahlfors_terminal_pruning_dichotomy
    {α β : Type*} (H : Graph α β) [H.Finite] (hH : H.Connected)
    (hnoleaf : ¬ ∃ x, H.IsLeaf x) :
    (H.edgeSet = ∅ ∧ H.vertexSet.ncard = 1) ∨
      (H.edgeSet.Nonempty ∧ ∀ x ∈ H.vertexSet, 2 ≤ H.degree x) := by
  classical
  by_cases hE : H.edgeSet = ∅
  · exact Or.inl ⟨hE,ahlfors_connected_edgeless_vertex_count H hH hE⟩
  · have hEn : H.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hE
    refine Or.inr ⟨hEn,?_⟩
    intro x hx
    have hdpos := ahlfors_connected_degree_pos_of_edge_nonempty H hH hEn hx
    have hdne : H.degree x ≠ 1 := fun hd => hnoleaf ⟨x,hx,hd⟩
    omega

/-- Ahlfors §§13–14 cancellation from an ACTUAL finite degree-one pruning
sequence. E−V is retained exactly. If all edges are pruned, the singleton
residue is explicitly retained and gives originalE+1=originalV; otherwise
the remaining named multigraph has minimum degree two. No Euler/crosscut
identification or final covering estimate is assumed. -/
theorem ahlfors_exists_pruned_core_with_exact_cancellation
    {α β : Type*} (G : Graph α β) [G.Finite] (hG : G.Connected) :
    ∃ (L : List α) (H : Graph α β),
      H = L.foldl (fun K x => K.deleteVerts {x}) G ∧ H ≤ G ∧ H.Connected ∧
      (∀ (P : List α) (x : α) (Q : List α), L = P ++ x :: Q →
        (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x) ∧
      G.edgeSet.ncard = H.edgeSet.ncard + L.length ∧
      G.vertexSet.ncard = H.vertexSet.ncard + L.length ∧
      (H.edgeSet.ncard : ℝ) - H.vertexSet.ncard =
        (G.edgeSet.ncard : ℝ) - G.vertexSet.ncard ∧
      ((H.edgeSet = ∅ ∧ H.vertexSet.ncard = 1 ∧ L.length = G.edgeSet.ncard ∧
          G.edgeSet.ncard + 1 = G.vertexSet.ncard) ∨
        (H.edgeSet.Nonempty ∧ ∀ x ∈ H.vertexSet, 2 ≤ H.degree x)) := by
  obtain ⟨L,H,hfold,hle,hconn,hnoleaf,htrace,hE,hV⟩ := ahlfors_exists_actual_leaf_pruning G hG
  let : H.Finite := Graph.Finite.of_le hle
  have hcancel : (H.edgeSet.ncard : ℝ) - H.vertexSet.ncard =
      (G.edgeSet.ncard : ℝ) - G.vertexSet.ncard := by
    rw [hE,hV,Nat.cast_add,Nat.cast_add]
    ring
  refine ⟨L,H,hfold,hle,hconn,htrace,hE,hV,hcancel,?_⟩
  rcases ahlfors_terminal_pruning_dichotomy H hconn hnoleaf with ⟨hzero,hVone⟩ | hcore
  · have hEzero : H.edgeSet.ncard = 0 := by simp [hzero]
    exact Or.inl ⟨hzero,hVone,by omega,by omega⟩
  · exact Or.inr hcore
end MCWDClassification