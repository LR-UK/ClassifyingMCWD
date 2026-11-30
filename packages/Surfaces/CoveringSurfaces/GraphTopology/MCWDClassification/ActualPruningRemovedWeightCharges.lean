module
public import MCWDClassification.FiniteLabelMeanChargeAlgebra
public import MCWDClassification.OriginalLabelledIncidenceWeightPartition

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Ahlfors §15's deleted-edge charge from the ACTUAL pruning trace and
ordinary ORIGINAL per-label mean comparisons. Actual original edge/vertex
pairing, weighted incidence partition and twice-counting are derived. -/
theorem actual_pruning_removed_weight_charge
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x)
    (label : β → ι) (w : β → ℝ) (hw : ∀ e ∈ E(G),0 ≤ w e)
    (ℓ : α → ℝ) (h : ℝ)
    (hcompare : ∀ x ∈ V(G),∀ i j,
      |(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) -
       (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = j),w e)| ≤ h*ℓ x) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    ((Fintype.card ι : ℝ)-2) * (∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e) ≤
      ((Fintype.card ι : ℝ)-1)*h*(∑ x ∈ L.toFinset,ℓ x) := by
  classical
  dsimp only
  let H := L.foldl (fun K x => K.deleteVerts {x}) G
  let D := ∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e
  let μ := fun x i => ∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e
  obtain ⟨hLN,hLmem⟩ := leaf_deletion_trace_nodup_and_mem G L htrace
  obtain ⟨Pairs,hfst,hnd,hE,hinc,hstage,hweight⟩ :=
    leaf_deletion_trace_original_weighted_pairing G L htrace w
  have hPN : Pairs.Nodup := List.Nodup.of_map Prod.fst (hfst.symm ▸ hLN)
  have hfirst (v : α → ℝ) : (∑ p ∈ Pairs.toFinset,v p.1) = ∑ x ∈ L.toFinset,v x := by
    rw [List.sum_toFinset (fun p : α × β => v p.1) hPN,List.sum_toFinset v hLN]
    rw [←hfst,List.map_map]
    rfl
  have hsecond : (∑ p ∈ Pairs.toFinset,w p.2) = D := by
    rw [List.sum_toFinset (fun p : α × β => w p.2) hPN]
    exact hweight.symm
  have hpbound (p : α × β) (hp : p ∈ Pairs.toFinset) :
      (Fintype.card ι : ℝ)*w p.2 ≤
        (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e p.1),w e) +
        ((Fintype.card ι : ℝ)-1)*h*ℓ p.1 := by
    have hpL : p ∈ Pairs := List.mem_toFinset.mp hp
    have hpe := hinc p hpL
    have hxG : p.1 ∈ V(G) := hpe.vertex_mem
    have hwe : w p.2 ≤ μ p.1 (label p.2) := by
      apply Finset.single_le_sum
      · intro e he
        exact hw e (Graph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      · exact Finset.mem_filter.mpr ⟨Graph.mem_edgeFinset.mpr hpe.edge_mem,hpe,rfl⟩
    have hh := finite_label_mean_distinguished_weight_bound (label p.2) (μ p.1)
      (w p.2) (h*ℓ p.1) hwe (hcompare p.1 hxG (label p.2))
    have hpartition := graph_original_labelled_incidence_weight_partition G G le_rfl label w p.1
    change (∑ i,μ p.1 i) = _ at hpartition
    rw [hpartition] at hh
    simpa only [mul_assoc] using hh
  have hs := Finset.sum_le_sum (fun p hp => hpbound p hp)
  have hs' : (Fintype.card ι : ℝ)*D ≤
      (∑ x ∈ L.toFinset,∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e) +
      ((Fintype.card ι : ℝ)-1)*h*(∑ x ∈ L.toFinset,ℓ x) := by
    have hInc := hfirst (fun x => ∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e)
    have hLen := hfirst ℓ
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,hInc,hLen,hsecond,mul_assoc] using hs
  have htwice := actual_pruning_deleted_vertex_incidence_weight_bound G L w hw
  change _ ≤ 2*D at htwice
  change ((Fintype.card ι : ℝ)-2)*D ≤ _
  nlinarith

/-- Explicit q−1 over q−2 form. Ahlfors normalizes the per-label error
h=(q−2)/(q−1)k to obtain the familiar removed-weight≤kL bound. -/
theorem actual_pruning_removed_weight_charge_div
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x)
    (label : β → ι) (w : β → ℝ) (hw : ∀ e ∈ E(G),0 ≤ w e)
    (ℓ : α → ℝ) (h : ℝ) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i j,
      |(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) -
       (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = j),w e)| ≤ h*ℓ x) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    (∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e) ≤
      (((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))*h*(∑ x ∈ L.toFinset,ℓ x) := by
  have hqr : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hq
  have hpos : 0 < (Fintype.card ι : ℝ)-2 := sub_pos.mpr hqr
  have hh := actual_pruning_removed_weight_charge G L htrace label w hw ℓ h hcompare
  dsimp only at hh ⊢
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ hpos).mpr
  nlinarith [hh]

end MCWDClassification
