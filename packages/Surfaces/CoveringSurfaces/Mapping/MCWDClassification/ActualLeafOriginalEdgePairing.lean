module
public import MCWDClassification.ActualLeafTraceWeightPartition
@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Actual successive singleton vertex deletion is a subgraph of the
original graph. This is used for the literal removed-edge accounting. -/
theorem graph_foldl_delete_singletons_le {α β : Type*}
    (G : Graph α β) (L : List α) :
    L.foldl (fun K x => K.deleteVerts {x}) G ≤ G := by
  induction L generalizing G with
  | nil => exact le_rfl
  | cons x L ih => exact (ih (G.deleteVerts {x})).trans Graph.deleteVerts_le

/-- Pair EACH actual deleted leaf with the ORIGINAL named edge removed
at that exact stage. Edge names are distinct and exhaust exactly the
original edges absent from the final graph. No matching, nodup, edge
partition or metric-charge identity is supplied. -/
theorem leaf_deletion_trace_original_edge_pairing {α β : Type*}
    (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x) :
    ∃ Pairs : List (α × β),Pairs.map Prod.fst = L ∧
      (Pairs.map Prod.snd).Nodup ∧
      {e | e ∈ Pairs.map Prod.snd} =
        E(G) \ E(L.foldl (fun K x => K.deleteVerts {x}) G) ∧
      (∀ p ∈ Pairs,G.Inc p.2 p.1) ∧
      ∀ (P : List (α × β)) (p : α × β) (Q : List (α × β)),Pairs = P ++ p :: Q →
        ((P.map Prod.fst).foldl (fun K x => K.deleteVerts {x}) G).Inc p.2 p.1 := by
  classical
  induction L generalizing G with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp,by simp⟩
  | cons x L ih =>
    have hx : G.IsLeaf x := by simpa only [List.nil_append,List.foldl_nil] using htrace [] x L rfl
    let G' := G.deleteVerts {x}
    let : G'.Finite := Graph.Finite.of_le Graph.deleteVerts_le
    have htail : ∀ (P : List α) (y : α) (Q : List α),L = P ++ y :: Q →
        (P.foldl (fun K z => K.deleteVerts {z}) G').IsLeaf y := by
      intro P y Q hsplit
      have h := htrace (x :: P) y Q (by simp only [List.cons_append];rw [hsplit])
      simpa only [List.foldl_cons] using h
    obtain ⟨P,hfst,hnd,hE,hinc,hstage⟩ := ih G' htail
    obtain ⟨e₀,he₀,huniq⟩ := hx.existsUnique_inc
    have hInc : G.incidenceSet x = {e₀} := by
      ext e
      constructor
      · intro he
        exact huniq e he
      · intro he
        rw [mem_singleton_iff.mp he]
        exact he₀
    have hG' : E(G') = E(G) \ {e₀} := by
      change E(G.deleteVerts {x}) = _
      rw [Graph.edgeSet_deleteVerts_singleton,hInc]
    let H := L.foldl (fun K y => K.deleteVerts {y}) G'
    have hHG' : H ≤ G' := graph_foldl_delete_singletons_le G' L
    have he₀notG' : e₀ ∉ E(G') := by rw [hG'];exact fun h => h.2 rfl
    have he₀notH : e₀ ∉ E(H) := fun h => he₀notG' (hHG'.edgeSet_mono h)
    have he₀notP : e₀ ∉ P.map Prod.snd := by
      intro h
      have he : e₀ ∈ E(G') \ E(H) := hE ▸ h
      exact he₀notG' he.1
    refine ⟨(x,e₀) :: P,?_,?_,?_,?_,?_⟩
    · simp only [List.map_cons,hfst]
    · simpa only [List.map_cons,List.nodup_cons] using And.intro he₀notP hnd
    · change {e | e ∈ e₀ :: P.map Prod.snd} = E(G) \ E(H)
      ext e
      constructor
      · intro he
        rcases List.mem_cons.mp he with he | he
        · subst e
          exact ⟨he₀.edge_mem,he₀notH⟩
        · have ht : e ∈ E(G') \ E(H) := hE ▸ he
          exact ⟨(Graph.deleteVerts_le : G' ≤ G).edgeSet_mono ht.1,ht.2⟩
      · rintro ⟨heG,heH⟩
        by_cases he : e = e₀
        · exact List.mem_cons.mpr (Or.inl he)
        · apply List.mem_cons.mpr
          apply Or.inr
          have ht : e ∈ E(G') \ E(H) := ⟨hG'.symm ▸ ⟨heG,he⟩,heH⟩
          change e ∈ {t | t ∈ P.map Prod.snd}
          exact hE.symm ▸ ht
    · intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]
        exact he₀
      · exact (hinc p hp).mono Graph.deleteVerts_le
    · intro B p Q hsplit
      cases B with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hsplit
        rw [←hsplit.1]
        exact he₀
      | cons b B =>
        simp only [List.cons_append,List.cons.injEq] at hsplit
        have hb : b = (x,e₀) := hsplit.1.symm
        subst b
        simpa only [List.map_cons,List.foldl_cons] using hstage B p Q hsplit.2

/-- Exact ORIGINAL removed-edge weight sum for the actual leaf-deletion
pairing. Arbitrary commutative additive weights are retained; this derives
the matching needed for length charges, without assuming a charge bound. -/
theorem leaf_deletion_trace_original_weighted_pairing {α β M : Type*} [AddCommMonoid M]
    (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x) (w : β → M) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    ∃ Pairs : List (α × β),Pairs.map Prod.fst = L ∧
      (Pairs.map Prod.snd).Nodup ∧
      {e | e ∈ Pairs.map Prod.snd} = E(G) \ E(H) ∧
      (∀ p ∈ Pairs,G.Inc p.2 p.1) ∧
      (∀ (P : List (α × β)) (p : α × β) (Q : List (α × β)),Pairs = P ++ p :: Q →
        ((P.map Prod.fst).foldl (fun K x => K.deleteVerts {x}) G).Inc p.2 p.1) ∧
      (∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e) = (Pairs.map (fun p => w p.2)).sum := by
  classical
  dsimp only
  obtain ⟨Pairs,hfst,hnd,hE,hinc,hstage⟩ := leaf_deletion_trace_original_edge_pairing G L htrace
  let H := L.foldl (fun K x => K.deleteVerts {x}) G
  have hFs : (Pairs.map Prod.snd).toFinset = G.edgeFinset.filter (fun e => e ∉ E(H)) := by
    ext e
    simp only [List.mem_toFinset,Finset.mem_filter,Graph.mem_edgeFinset]
    change (e ∈ {t | t ∈ Pairs.map Prod.snd}) ↔ e ∈ E(G) ∧ e ∉ E(H)
    rw [hE]
    rfl
  have hs := List.sum_toFinset w hnd
  rw [hFs] at hs
  refine ⟨Pairs,hfst,hnd,hE,hinc,hstage,?_⟩
  simpa only [List.map_map,Function.comp_def] using hs
end MCWDClassification

