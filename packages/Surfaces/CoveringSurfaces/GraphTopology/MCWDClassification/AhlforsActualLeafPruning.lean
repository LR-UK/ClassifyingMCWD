module
public import MCWDClassification.AhlforsLeafDeletion

@[expose] public section
noncomputable section
open Set Function
open scoped Graph
namespace MCWDClassification

private theorem ahlfors_leaf_pruning_aux {α β : Type*} :
    ∀ n : ℕ, ∀ G : Graph α β, G.Finite → G.vertexSet.ncard ≤ n → G.Connected →
      ∃ (L : List α) (H : Graph α β),
        H = L.foldl (fun K x => K.deleteVerts {x}) G ∧ H ≤ G ∧ H.Connected ∧
        (¬ ∃ x, H.IsLeaf x) ∧
        (∀ (P : List α) (x : α) (Q : List α), L = P ++ x :: Q →
          (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x) ∧
        G.edgeSet.ncard = H.edgeSet.ncard + L.length ∧
        G.vertexSet.ncard = H.vertexSet.ncard + L.length := by
  classical
  intro n
  induction n with
  | zero =>
      intro G hfin hbound hG
      let : G.Finite := hfin
      have hpos := (Set.ncard_pos (Graph.finite_vertexSet G)).mpr hG.nonempty
      omega
  | succ n ih =>
      intro G hfin hbound hG
      let : G.Finite := hfin
      by_cases hleaf : ∃ x, G.IsLeaf x
      · obtain ⟨x,hx⟩ := hleaf
        let G' := G.deleteVerts {x}
        have hfin' : G'.Finite := Graph.Finite.of_le Graph.deleteVerts_le
        have hconn' : G'.Connected := ahlfors_connected_delete_leaf G hG hx
        have hcounts := ahlfors_delete_leaf_exact_counts G hx
        have hV : G'.vertexSet.ncard + 1 = G.vertexSet.ncard := hcounts.1
        have hE : G'.edgeSet.ncard + 1 = G.edgeSet.ncard := hcounts.2
        have hbound' : G'.vertexSet.ncard ≤ n := by omega
        obtain ⟨L,H,hfold,hHG,hH,hnoleaf,htrace,hEH,hVH⟩ := ih G' hfin' hbound' hconn'
        refine ⟨x :: L,H,?_,hHG.trans Graph.deleteVerts_le,hH,hnoleaf,?_,?_,?_⟩
        · simpa only [List.foldl_cons] using hfold
        · intro P y Q hsplit
          cases P with
          | nil =>
              simp only [List.nil_append,List.cons.injEq] at hsplit
              have hy : G.IsLeaf y := by rw [←hsplit.1];exact hx
              simpa only [List.foldl_nil] using hy
          | cons z P =>
              simp only [List.cons_append,List.cons.injEq] at hsplit
              have hzx : z = x := hsplit.1.symm
              subst z
              simpa only [List.foldl_cons] using htrace P y Q hsplit.2
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
      · refine ⟨[],G,rfl,le_rfl,hG,hleaf,?_,by simp,by simp⟩
        intro P x Q hsplit
        have hh := congrArg List.length hsplit
        simp only [List.length_nil,List.length_append,List.length_cons] at hh
        omega

/-- Ahlfors §13 degree-one pruning as an ACTUAL finite deletion sequence
of the named multigraph. Every deleted vertex is a leaf at that exact
stage; connectedness remains; one edge and one vertex cancel per deletion.
The residual graph is not replaced by an abstract count or simple graph. -/
theorem ahlfors_exists_actual_leaf_pruning
    {α β : Type*} (G : Graph α β) [G.Finite] (hG : G.Connected) :
    ∃ (L : List α) (H : Graph α β),
      H = L.foldl (fun K x => K.deleteVerts {x}) G ∧ H ≤ G ∧ H.Connected ∧
      (¬ ∃ x, H.IsLeaf x) ∧
      (∀ (P : List α) (x : α) (Q : List α), L = P ++ x :: Q →
        (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x) ∧
      G.edgeSet.ncard = H.edgeSet.ncard + L.length ∧
      G.vertexSet.ncard = H.vertexSet.ncard + L.length :=
  ahlfors_leaf_pruning_aux G.vertexSet.ncard G inferInstance le_rfl hG
end MCWDClassification