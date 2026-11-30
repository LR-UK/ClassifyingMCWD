module
public import MCWDClassification.FiniteLabelMeanChargeAlgebra
public import MCWDClassification.LowDegreeCoreMissingLabel
public import MCWDClassification.ActualPruningRetainedEndpointWeights

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Ahlfors §15's low-core weight charge, derived from actual missing
labels and actual ORIGINAL removed-edge incidences. No charge sum, missing
label, or retained-endpoint matching is an assumed conclusion. -/
theorem actual_pruning_low_core_weight_charge
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (L : List α)
    (label : β → ι) (w : β → ℝ) (hw : ∀ e ∈ E(G),0 ≤ w e)
    (ℓ : α → ℝ) (h : ℝ) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i j,
      |(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e) -
       (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = j),w e)| ≤ h*ℓ x) :
    let H := L.foldl (fun K x => K.deleteVerts {x}) G
    let S := G.vertexFinset.filter (fun x => x ∈ V(H) ∧ H.degree x < Fintype.card ι)
    (∑ x ∈ S,∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x),w e) ≤
      ((Fintype.card ι : ℝ)-1)*(∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e) +
      ((Fintype.card ι : ℝ)-1)*h*(∑ x ∈ S,ℓ x) := by
  classical
  dsimp only
  let H := L.foldl (fun K x => K.deleteVerts {x}) G
  let S := G.vertexFinset.filter (fun x => x ∈ V(H) ∧ H.degree x < Fintype.card ι)
  let μ := fun x i => ∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e
  let ν := fun x i => ∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x ∧ label e = i),w e
  let B := fun x => ∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H) ∧ G.Inc e x),w e
  let D := ∑ e ∈ G.edgeFinset.filter (fun e => e ∉ E(H)),w e
  have hle : H ≤ G := graph_foldl_delete_singletons_le G L
  have hqpos : 0 < Fintype.card ι := by omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hqpos
  have hm (x : α) : ∃ i : ι, x ∈ S → ∀ e, H.Inc e x → label e ≠ i := by
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := graph_low_degree_exists_missing_original_label G H hle label x
        (Finset.mem_filter.mp hx).2.2
      exact ⟨i,fun _ => hi⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty ι),fun h => False.elim (hx h)⟩
  choose miss hmiss using hm
  have hμB (x : α) (hx : x ∈ S) : μ x (miss x) ≤ B x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      obtain ⟨heG,heInc,helab⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨heG,?_,heInc⟩
      intro heH
      exact hmiss x hx e ((hle.inc_congr heH).mpr heInc) helab
    · intro e he _
      exact hw e (Graph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
  have hcoef : 0 ≤ (Fintype.card ι : ℝ)-1 := by
    have hqr : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hq
    linarith
  have hpoint (x : α) (hx : x ∈ S) :
      (∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x),w e) ≤
      ((Fintype.card ι : ℝ)-1)*B x + ((Fintype.card ι : ℝ)-1)*h*ℓ x := by
    have hxG := Graph.mem_vertexFinset.mp (Finset.mem_filter.mp hx).1
    have hνzero : ν x (miss x) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have he' := (Finset.mem_filter.mp he).2
      exact False.elim (hmiss x hx e he'.1 he'.2)
    have hνsub : ∀ i,ν x i ≤ μ x i :=
      fun i => graph_original_labelled_incidence_weight_mono G H hle label w hw x i
    have hh := finite_label_mean_missing_label_bound (miss x) (μ x) (ν x)
      (h*ℓ x) hνzero hνsub (fun i => hcompare x hxG i (miss x))
    have hpart := graph_original_labelled_incidence_weight_partition G H hle label w x
    change (∑ i,ν x i) = _ at hpart
    rw [hpart] at hh
    have hmon := mul_le_mul_of_nonneg_left (hμB x hx) hcoef
    nlinarith
  have hsum := Finset.sum_le_sum (fun x hx => hpoint x hx)
  have hBnon (x : α) : 0 ≤ B x := Finset.sum_nonneg
    (fun e he => hw e (Graph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1))
  have hBS : (∑ x ∈ S,B x) ≤ D := by
    have hsub : S ⊆ G.vertexFinset.filter (fun x => x ∈ V(H)) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩
    calc
      _ ≤ ∑ x ∈ G.vertexFinset.filter (fun x => x ∈ V(H)),B x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hBnon x)
      _ ≤ D := actual_pruning_retained_vertex_removed_weight_bound G L w hw
  have hsum' : (∑ x ∈ S,∑ e ∈ G.edgeFinset.filter (fun e => H.Inc e x),w e) ≤
      ((Fintype.card ι : ℝ)-1)*(∑ x ∈ S,B x) +
        ((Fintype.card ι : ℝ)-1)*h*(∑ x ∈ S,ℓ x) := by
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,mul_assoc] using hsum
  change _ ≤ ((Fintype.card ι : ℝ)-1)*D + _
  exact hsum'.trans (add_le_add (mul_le_mul_of_nonneg_left hBS hcoef) le_rfl)

end MCWDClassification
