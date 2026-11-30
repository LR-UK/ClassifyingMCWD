module
public import Schoenflies.Graph.Degree
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Data.Set.Card.Arithmetic
@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
namespace MCWDClassification

/-- ORIGINAL edge labels partition actual incident edges in ANY retained
subgraph, including the pruned graph. The count uses that subgraph's real
incidences and degree; it does not transfer an original q*d lower bound
after edge deletion. Loops retain their extra degree contribution. -/
theorem graph_original_labelled_incidence_partition
    {α β ι : Type*} [Fintype ι] (G H : Graph α β) [G.Finite] (hle : H ≤ G)
    (T : ι → Finset β) (hlabels : ∀ e ∈ E(G),∃! i,e ∈ T i) (x : α) :
    (∑ i,(H.incidenceSet x ∩ (T i : Set β)).ncard) = (H.incidenceSet x).ncard ∧
      (∑ i,(H.incidenceSet x ∩ (T i : Set β)).ncard) ≤ H.degree x := by
  classical
  let : H.Finite := Graph.Finite.of_le hle
  let S := fun i => H.incidenceSet x ∩ (T i : Set β)
  have hfinite (i : ι) : (S i).Finite := (T i).finite_toSet.subset inter_subset_right
  have hpair : Pairwise (Disjoint on S) := by
    intro i j hij
    apply disjoint_left.mpr
    intro e hei hej
    have heG : e ∈ E(G) := (hei.1.mono hle).edge_mem
    exact hij ((hlabels e heG).unique hei.2 hej.2)
  have hcover : (⋃ i,S i) = H.incidenceSet x := by
    apply Subset.antisymm
    · exact iUnion_subset (fun _ => inter_subset_left)
    · intro e he
      obtain ⟨i,hi,_⟩ := hlabels e (he.mono hle).edge_mem
      exact mem_iUnion.mpr ⟨i,he,hi⟩
  have heq : (∑ i,(S i).ncard) = (H.incidenceSet x).ncard := by
    simpa only [hcover,finsum_eq_sum_of_fintype] using (Set.ncard_iUnion_of_finite hfinite hpair).symm
  exact ⟨heq,heq.trans_le (H.ncard_incidenceSet_le_degree x)⟩

/-- Explicit ORIGINAL-label incidence debit under actual subgraph deletion.
The lost original incidences are retained as a separate finite charge;
original and pruned vertex degrees are never silently identified. -/
theorem graph_original_labelled_incidence_deletion_partition
    {α β ι : Type*} (G H : Graph α β) (hle : H ≤ G)
    (T : ι → Finset β) (x : α) (i : ι) :
    (G.incidenceSet x ∩ (T i : Set β)).ncard =
      (H.incidenceSet x ∩ (T i : Set β)).ncard +
        ((G.incidenceSet x ∩ (T i : Set β)) \ (H.incidenceSet x ∩ (T i : Set β))).ncard := by
  have hsub : H.incidenceSet x ∩ (T i : Set β) ⊆ G.incidenceSet x ∩ (T i : Set β) :=
    fun _ he => ⟨he.1.mono hle,he.2⟩
  have hfin : (G.incidenceSet x ∩ (T i : Set β)).Finite :=
    (T i).finite_toSet.subset inter_subset_right
  simpa only [Nat.add_comm] using (Set.ncard_sdiff_add_ncard_of_subset hsub hfin).symm
end MCWDClassification
