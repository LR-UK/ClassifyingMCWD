module
public import MCWDClassification.ActualPruningRemovedWeightCharges
public import MCWDClassification.ActualPruningLowCoreWeightCharges
public import MCWDClassification.FiniteGraphWeightedIncidenceBounds
public import MCWDClassification.AhlforsFiniteGraphCore

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Deleted and retained-low vertex charges consume disjoint subsets of
ORIGINAL vertices. This is real-valued bookkeeping for the ACTUAL trace. -/
theorem actual_pruning_deleted_low_vertex_weight_budget
    {α β : Type*} (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x)
    (ℓ : α → ℝ) (hℓ : ∀ x ∈ V(G),0 ≤ ℓ x) (q : ℕ) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    let S := G.vertexFinset.filter (fun x => x ∈ V(H) ∧ H.degree x < q)
    (∑ x ∈ L.toFinset,ℓ x)+(∑ x ∈ S,ℓ x) ≤ ∑ x ∈ G.vertexFinset,ℓ x := by
  classical
  dsimp only
  let H := L.foldl (fun K x => K.deleteVerts {x}) G
  let S := G.vertexFinset.filter (fun x => x ∈ V(H) ∧ H.degree x < q)
  have hLmem := (leaf_deletion_trace_nodup_and_mem G L htrace).2
  have hLsub : L.toFinset ⊆ G.vertexFinset := fun x hx =>
    Graph.mem_vertexFinset.mpr (hLmem x (List.mem_toFinset.mp hx))
  have hSsub : S ⊆ G.vertexFinset := Finset.filter_subset _ _
  have hdis : Disjoint L.toFinset S := by
    apply Finset.disjoint_left.mpr
    intro x hxL hxS
    have hxH := (Finset.mem_filter.mp hxS).2.1
    have hxnot : x ∉ L := (vertexSet_foldl_delete_singletons G L ▸ hxH).2
    exact hxnot (List.mem_toFinset.mp hxL)
  rw [←Finset.sum_union hdis]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hLsub hSsub)
    (fun x hx _ => hℓ x (Graph.mem_vertexFinset.mp hx))

/-- Source-backed weighted Ahlfors core estimate. The actual low-core and
deleted charges are derived internally from ordinary original label means;
native high-degree double counting supplies the defect term. A conservative
factor2 avoids any bipartite/loopless assumption. -/
theorem actual_pruning_core_total_weight_bound
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x)
    (hmin : ∀ x ∈ V(L.foldl (fun K y => K.deleteVerts {y}) G),
      2 ≤ (L.foldl (fun K y => K.deleteVerts {y}) G).degree x)
    (label : β → ι) (w : β → ℝ) (hw0 : ∀ e ∈ E(G),0 ≤ w e)
    (hw1 : ∀ e ∈ E(G),w e ≤ 1) (ℓ : α → ℝ) (hℓ : ∀ x ∈ V(G),0 ≤ ℓ x)
    (h : ℝ) (hh : 0 ≤ h) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i j,
      |(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) -
       (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = j),w e)| ≤ h*ℓ x) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    ((Fintype.card ι : ℝ)-2)*(∑ e ∈ G.edgeFinset,w e) ≤
      2*(Fintype.card ι : ℝ)*((E(H).ncard : ℝ)-V(H).ncard) +
      (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)*h*(∑ x ∈ G.vertexFinset,ℓ x) := by
  classical
  dsimp only
  let H := L.foldl (fun K x => K.deleteVerts {x}) G
  have hHG : H ≤ G := graph_foldl_delete_singletons_le G L
  let : H.Finite := Graph.Finite.of_le hHG
  let q : ℝ := Fintype.card ι
  let D := ∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e
  let T := ∑ e ∈ G.edgeFinset,w e
  let R := ∑ e ∈ H.edgeFinset,w e
  let I := ∑ x ∈ H.vertexFinset.filter (fun x => H.degree x < Fintype.card ι),
    ∑ e ∈ H.edgeFinset.filter (fun e => H.Inc e x),w e
  let B := ∑ x ∈ H.vertexFinset.filter (fun x => Fintype.card ι ≤ H.degree x),(H.degree x : ℝ)
  let Ld := ∑ x ∈ L.toFinset,ℓ x
  let Ll := ∑ x ∈ H.vertexFinset.filter (fun x => H.degree x < Fintype.card ι),ℓ x
  let Lt := ∑ x ∈ G.vertexFinset,ℓ x
  let χ : ℝ := (E(H).ncard : ℝ)-V(H).ncard
  have hqR : 2 < q := by dsimp [q]; exact_mod_cast hq
  have hq2 : 0 ≤ q-2 := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q-1 := by linarith
  have hHw0 : ∀ e ∈ E(H),0 ≤ w e := fun e he => hw0 e (hHG.edgeSet_mono he)
  have hHw1 : ∀ e ∈ E(H),w e ≤ 1 := fun e he => hw1 e (hHG.edgeSet_mono he)
  have hpart : T = D+R := finite_subgraph_edge_weight_partition G H hHG w
  have hD : (q-2)*D ≤ (q-1)*h*Ld :=
    actual_pruning_removed_weight_charge G L htrace label w hw0 ℓ h hcompare
  have hS : G.vertexFinset.filter (fun x => x ∈ V(H) ∧ H.degree x < Fintype.card ι) =
      H.vertexFinset.filter (fun x => H.degree x < Fintype.card ι) := by
    rw [←finite_subgraph_vertexFinset_filter_eq G H hHG,Finset.filter_filter]
  have hLow : I ≤ (q-1)*D+(q-1)*h*Ll := by
    have hb := actual_pruning_low_core_weight_charge G L label w hw0 ℓ h hq hcompare
    dsimp only at hb
    change (∑ x ∈ G.vertexFinset.filter (fun x => x ∈ V(H) ∧ H.degree x < Fintype.card ι),
      ∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x),w e) ≤
      (q-1)*D+(q-1)*h*(∑ x ∈ G.vertexFinset.filter
        (fun x => x ∈ V(H) ∧ H.degree x < Fintype.card ι),ℓ x) at hb
    rw [hS] at hb
    simp_rw [finite_subgraph_incidence_filter_eq G H hHG] at hb
    exact hb
  have hHigh : (q-2)*B ≤ 2*q*χ := by
    have hb := ahlfors_finite_graph_high_degree_bound H (fun x => Fintype.card ι ≤ H.degree x) q
      (by linarith) hmin (fun x _ hx => by dsimp [q]; exact_mod_cast hx)
    simpa only [Graph.card_edgeFinset,Graph.card_vertexFinset] using hb
  have hR : R ≤ I+B := by
    calc
      R ≤ ∑ x ∈ H.vertexFinset,∑ e ∈ H.edgeFinset.filter (fun e => H.Inc e x),w e :=
        finite_graph_nonnegative_edge_weight_le_incidence_sum H w hHw0
      _ ≤ ∑ x ∈ H.vertexFinset,if H.degree x < Fintype.card ι then
          (∑ e ∈ H.edgeFinset.filter (fun e => H.Inc e x),w e) else (H.degree x : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : H.degree x < Fintype.card ι
        · simp only [hx,ite_true,le_refl]
        · simp only [hx,ite_false]
          exact finite_graph_incidence_weight_le_degree H w hHw1 x
      _ = I+B := by
        dsimp [I,B]
        simp_rw [Finset.sum_filter]
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : H.degree x < Fintype.card ι
        · simp [hx,not_le.mpr hx]
        · simp [hx,le_of_not_gt hx]
  have hlen : Ld+Ll ≤ Lt := by
    have hb := actual_pruning_deleted_low_vertex_weight_budget G L htrace ℓ hℓ (Fintype.card ι)
    dsimp only at hb
    change Ld+(∑ x ∈ G.vertexFinset.filter
      (fun x => x ∈ V(H) ∧ H.degree x < Fintype.card ι),ℓ x) ≤ Lt at hb
    rw [hS] at hb
    exact hb
  have hLl0 : 0 ≤ Ll := Finset.sum_nonneg (fun x hx =>
    hℓ x (hHG.vertexSet_mono (Graph.mem_vertexFinset.mp (Finset.mem_filter.mp hx).1)))
  have hcoef : 0 ≤ q*(q-1)*h := mul_nonneg (mul_nonneg hq0 hq1) hh
  have hbound : (q-2)*T ≤ 2*q*χ+q*(q-1)*h*Lt := by
    calc
      (q-2)*T = (q-2)*D+(q-2)*R := by rw [hpart]; ring
      _ ≤ (q-2)*D+(q-2)*(I+B) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hq2)
      _ ≤ (q-2)*D+(q-2)*((q-1)*D+(q-1)*h*Ll+B) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hLow le_rfl) hq2)
      _ = q*((q-2)*D)+(q-2)*(q-1)*h*Ll+(q-2)*B := by ring
      _ ≤ q*((q-1)*h*Ld)+(q-2)*(q-1)*h*Ll+2*q*χ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hD hq0) le_rfl) hHigh
      _ ≤ 2*q*χ+q*(q-1)*h*(Ld+Ll) := by
        have hz : 0 ≤ 2*(q-1)*h*Ll := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq1) hh) hLl0
        nlinarith
      _ ≤ 2*q*χ+q*(q-1)*h*Lt := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlen hcoef)
  exact hbound

end MCWDClassification
