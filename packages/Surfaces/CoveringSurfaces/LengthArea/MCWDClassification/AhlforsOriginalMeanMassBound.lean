module
public import MCWDClassification.AhlforsActualConnectedGraphWeightBound

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- The actual ORIGINAL weighted handshake upper bound; loops count once
as incidence and twice as degree, parallel edge names remain distinct. -/
theorem finite_graph_incidence_weight_sum_le_twice_edge_weight
    {α β : Type*} (G : Graph α β) [G.Finite] (w : β → ℝ)
    (hw : ∀ e ∈ E(G),0 ≤ w e) :
    (∑ x ∈ G.vertexFinset,∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e) ≤
      2*(∑ e ∈ G.edgeFinset,w e) := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have heG := Graph.mem_edgeFinset.mp he
  have hset : ((G.vertexFinset.filter (fun x => G.Inc e x)) : Set α) = {x | G.Inc e x} := by
    ext x
    simp only [Finset.mem_coe,Finset.mem_filter,Graph.mem_vertexFinset,mem_ofPred_eq]
    exact ⟨fun h => h.2,fun h => ⟨h.vertex_mem,h⟩⟩
  have hcard : (G.vertexFinset.filter (fun x => G.Inc e x)).card ≤ 2 := by
    have hc := G.ncard_inc_add_ncard_isLoopAt heG
    rw [←hset,Set.ncard_coe_finset] at hc
    omega
  have heq : (∑ x ∈ G.vertexFinset,if G.Inc e x then w e else 0) =
      ((G.vertexFinset.filter (fun x => G.Inc e x)).card : ℝ)*w e := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw e heG)

/-- Pure graph/mean part of the source principal estimate. ORDINARY
original label means close to each vertex's actual normalized mass imply
a uniform defect coefficient12. All pruning/cancellation/weight charges
are derived; no area aggregation, principal inequality, geometric layer
normalization or analytic mean comparison is asserted as proved here. -/
theorem ahlfors_actual_connected_graph_normalized_mass_bound
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (hG : G.Connected)
    (label : β → ι) (w : β → ℝ) (hw0 : ∀ e ∈ E(G),0 ≤ w e)
    (hw1 : ∀ e ∈ E(G),w e ≤ 1) (ℓ : α → ℝ) (hℓ : ∀ x ∈ V(G),0 ≤ ℓ x)
    (M : α → ℝ) (h : ℝ) (hh : 0 ≤ h) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i,
      |M x-(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e)| ≤ h*ℓ x) :
    (∑ x ∈ G.vertexFinset,M x) ≤
      12*max ((E(G).ncard : ℝ)-V(G).ncard) 0 +
      (4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*h*
        (∑ x ∈ G.vertexFinset,ℓ x) := by
  classical
  let μ := fun x i => ∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e
  have hpair : ∀ x ∈ V(G),∀ i j, |μ x i-μ x j| ≤ (2*h)*ℓ x := by
    intro x hx i j
    have hi := hcompare x hx i
    have hj := hcompare x hx j
    have ht := abs_sub_le (μ x i) (M x) (μ x j)
    rw [abs_sub_comm (μ x i) (M x)] at ht
    change |M x-μ x i| ≤ _ at hi
    change |M x-μ x j| ≤ _ at hj
    nlinarith
  have hqpos : 0 < Fintype.card ι := by omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hqpos
  let i₀ : ι := Classical.choice (inferInstance : Nonempty ι)
  have hpoint (x : α) (hx : x ∈ V(G)) :
      M x ≤ (∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e)+h*ℓ x := by
    have hi := (abs_le.mp (hcompare x hx i₀)).2
    have hm : μ x i₀ ≤ ∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2.1⟩
      · intro e he _
        exact hw0 e (Graph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    change M x-μ x i₀ ≤ _ at hi
    linarith
  have hsum := Finset.sum_le_sum (fun x hx => hpoint x (Graph.mem_vertexFinset.mp hx))
  have hsum' : (∑ x ∈ G.vertexFinset,M x) ≤
      2*(∑ e ∈ G.edgeFinset,w e)+h*(∑ x ∈ G.vertexFinset,ℓ x) := by
    have ht := finite_graph_incidence_weight_sum_le_twice_edge_weight G w hw0
    have hs : (∑ x ∈ G.vertexFinset,M x) ≤
        (∑ x ∈ G.vertexFinset,∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x),w e) +
        h*(∑ x ∈ G.vertexFinset,ℓ x) := by
      simpa only [Finset.sum_add_distrib,←Finset.mul_sum] using hsum
    exact hs.trans (add_le_add ht le_rfl)
  have hEdge := ahlfors_actual_connected_graph_weight_bound_uniform_defect G hG label w hw0 hw1 ℓ hℓ
    (2*h) (by linarith) hq hpair
  calc
    _ ≤ 2*(∑ e ∈ G.edgeFinset,w e)+h*(∑ x ∈ G.vertexFinset,ℓ x) := hsum'
    _ ≤ 2*(6*max ((E(G).ncard : ℝ)-V(G).ncard) 0+
        ((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))*(2*h)*
          (∑ x ∈ G.vertexFinset,ℓ x))+h*(∑ x ∈ G.vertexFinset,ℓ x) :=
      add_le_add (mul_le_mul_of_nonneg_left hEdge (by norm_num)) le_rfl
    _ = _ := by ring

end MCWDClassification
