module
public import MCWDClassification.ActualPruningCoreTotalWeight
public import MCWDClassification.AhlforsPrunedCoreCancellation

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- The completely-pruned exception is retained explicitly: all original
edge weight is charged to relative length, with NO false nonnegative E−V
claim for the remaining singleton. -/
theorem actual_pruning_edgeless_total_weight_bound
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (L : List α)
    (htrace : ∀ (P : List α) (x : α) (Q : List α),L = P ++ x :: Q →
      (P.foldl (fun K y => K.deleteVerts {y}) G).IsLeaf x)
    (hE : E(L.foldl (fun K x => K.deleteVerts {x}) G) = ∅)
    (label : β → ι) (w : β → ℝ) (hw0 : ∀ e ∈ E(G),0 ≤ w e)
    (ℓ : α → ℝ) (hℓ : ∀ x ∈ V(G),0 ≤ ℓ x)
    (h : ℝ) (hh : 0 ≤ h) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i j,
      |(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) -
       (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = j),w e)| ≤ h*ℓ x) :
    ((Fintype.card ι : ℝ)-2)*(∑ e ∈ G.edgeFinset,w e) ≤
      ((Fintype.card ι : ℝ)-1)*h*(∑ x ∈ G.vertexFinset,ℓ x) := by
  classical
  have hb := actual_pruning_removed_weight_charge G L htrace label w hw0 ℓ h hcompare
  dsimp only at hb
  rw [hE] at hb
  simp only [mem_empty_iff_false,not_false_eq_true,Finset.filter_true] at hb
  have hLmem := (leaf_deletion_trace_nodup_and_mem G L htrace).2
  have hsub : L.toFinset ⊆ G.vertexFinset := fun x hx =>
    Graph.mem_vertexFinset.mpr (hLmem x (List.mem_toFinset.mp hx))
  have hlen : (∑ x ∈ L.toFinset,ℓ x) ≤ ∑ x ∈ G.vertexFinset,ℓ x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hℓ x (Graph.mem_vertexFinset.mp hx))
  have hqr : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hq
  have hcoef : 0 ≤ ((Fintype.card ι : ℝ)-1)*h := mul_nonneg (by linarith) hh
  exact hb.trans (mul_le_mul_of_nonneg_left hlen hcoef)

/-- Ahlfors §§14–15 total ORIGINAL weight bound, with ACTUAL leaf pruning,
missing labels, endpoint double counting and exact E−V cancellation all
proved. The max retains the completely-pruned singleton exception. Ordinary
per-label mean comparisons are the sole analytic input; no charge/principal
inequality or bipartite/simplegraph premise is assumed. -/
theorem ahlfors_actual_connected_graph_total_weight_bound
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (hG : G.Connected)
    (label : β → ι) (w : β → ℝ) (hw0 : ∀ e ∈ E(G),0 ≤ w e)
    (hw1 : ∀ e ∈ E(G),w e ≤ 1) (ℓ : α → ℝ) (hℓ : ∀ x ∈ V(G),0 ≤ ℓ x)
    (h : ℝ) (hh : 0 ≤ h) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i j,
      |(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) -
       (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = j),w e)| ≤ h*ℓ x) :
    ((Fintype.card ι : ℝ)-2)*(∑ e ∈ G.edgeFinset,w e) ≤
      2*(Fintype.card ι : ℝ)*max ((E(G).ncard : ℝ)-V(G).ncard) 0 +
      (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)*h*(∑ x ∈ G.vertexFinset,ℓ x) := by
  classical
  obtain ⟨L,H,hfold,hle,hconn,htrace,hE,hV,hcancel,hcases⟩ :=
    ahlfors_exists_pruned_core_with_exact_cancellation G hG
  let q : ℝ := Fintype.card ι
  let χ : ℝ := (E(G).ncard : ℝ)-V(G).ncard
  let B := ∑ x ∈ G.vertexFinset,ℓ x
  have hqR : 2 < q := by dsimp [q]; exact_mod_cast hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q-1 := by linarith
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun x hx => hℓ x (Graph.mem_vertexFinset.mp hx))
  have hχ0 : 0 ≤ max χ 0 := le_max_right _ _
  rcases hcases with ⟨hzero,hVone,hfull,htree⟩ | ⟨hnon,hmin⟩
  · have hb := actual_pruning_edgeless_total_weight_bound G L htrace
      (by rw [←hfold];exact hzero) label w hw0 ℓ hℓ h hh hq hcompare
    have hrest : (q-1)*h*B ≤ 2*q*max χ 0+q*(q-1)*h*B := by
      have hp : 0 ≤ 2*q*max χ 0 := mul_nonneg (mul_nonneg (by norm_num) hq0) hχ0
      have hs : 0 ≤ (q-1)^2*h*B := mul_nonneg (mul_nonneg (sq_nonneg _) hh) hB0
      nlinarith
    exact hb.trans hrest
  · have hb := actual_pruning_core_total_weight_bound G L htrace
      (by intro x hx;rw [←hfold] at hx ⊢;exact hmin x hx)
      label w hw0 hw1 ℓ hℓ h hh hq hcompare
    dsimp only at hb
    rw [←hfold,hcancel] at hb
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left χ 0)
      (mul_nonneg (by norm_num) hq0)) le_rfl)

/-- The original defect coefficient can be chosen UNIFORMLY as6 for all
q>=3; the stage-dependent relative-length coefficient remains explicit.
This conservative form suffices for the actual finite-area assembly. -/
theorem ahlfors_actual_connected_graph_weight_bound_uniform_defect
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (hG : G.Connected)
    (label : β → ι) (w : β → ℝ) (hw0 : ∀ e ∈ E(G),0 ≤ w e)
    (hw1 : ∀ e ∈ E(G),w e ≤ 1) (ℓ : α → ℝ) (hℓ : ∀ x ∈ V(G),0 ≤ ℓ x)
    (h : ℝ) (hh : 0 ≤ h) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i j,
      |(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) -
       (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = j),w e)| ≤ h*ℓ x) :
    (∑ e ∈ G.edgeFinset,w e) ≤
      6*max ((E(G).ncard : ℝ)-V(G).ncard) 0 +
      ((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))*h*
        (∑ x ∈ G.vertexFinset,ℓ x) := by
  let q : ℝ := Fintype.card ι
  let χ : ℝ := (E(G).ncard : ℝ)-V(G).ncard
  let B := ∑ x ∈ G.vertexFinset,ℓ x
  have hqNat : 3 ≤ Fintype.card ι := by omega
  have hq3 : (3 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hqNat
  have hqpos : 0 < q-2 := by linarith
  have hb := ahlfors_actual_connected_graph_total_weight_bound G hG label w hw0 hw1 ℓ hℓ h hh hq hcompare
  have hcancel : (q-2)*(q*(q-1)/(q-2)*h*B) = q*(q-1)*h*B := by field_simp
  apply (mul_le_mul_iff_right₀ hqpos).mp
  calc
    (q-2)*(∑ e ∈ G.edgeFinset,w e) ≤ 2*q*max χ 0+q*(q-1)*h*B := hb
    _ ≤ (q-2)*(6*max χ 0+(q*(q-1)/(q-2))*h*B) := by
      rw [mul_add,hcancel]
      have hz := le_max_right χ 0
      nlinarith

end MCWDClassification
