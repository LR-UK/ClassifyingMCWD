module
public import MCWDClassification.OriginalLabelledIncidencePruning
public import MCWDClassification.ActualPruningWeightedIncidence

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- An actual unique ORIGINAL edge label partitions weighted incidences
in EVERY retained subgraph. No debit or matching identity is a premise. -/
theorem graph_original_labelled_incidence_weight_partition
    {α β ι : Type*} [Fintype ι] (G H : Graph α β) [G.Finite] (_hle : H ≤ G)
    (label : β → ι) (w : β → ℝ) (x : α) :
    (∑ i, ∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x ∧ label e = i), w e) =
      ∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x), w e := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : H.Inc e x
  · simp only [he,true_and]
    simp
  · simp only [he,false_and,ite_false,Finset.sum_const_zero]

/-- Weighted original means dominate retained means for nonnegative actual
edge weights. This follows from actual incidence monotonicity. -/
theorem graph_original_labelled_incidence_weight_mono
    {α β ι : Type*} (G H : Graph α β) [G.Finite] (hle : H ≤ G)
    (label : β → ι) (w : β → ℝ) (hw : ∀ e ∈ E(G),0 ≤ w e) (x : α) (i : ι) :
    (∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x ∧ label e = i), w e) ≤
      ∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i), w e := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG,heH,helabel⟩
    exact Finset.mem_filter.mpr ⟨heG,heH.mono hle,helabel⟩
  · intro e he _
    exact hw e (Graph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)

end MCWDClassification
