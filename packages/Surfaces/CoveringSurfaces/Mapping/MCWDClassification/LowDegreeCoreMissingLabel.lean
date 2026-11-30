module
public import MCWDClassification.OriginalLabelledIncidenceWeightPartition

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- A real retained vertex of degree<q misses an ORIGINAL label. Derived
by the actual incidence/cardinality bound, with loops counted twice in the
degree and parallel edges retaining their separate original names. -/
theorem graph_low_degree_exists_missing_original_label
    {α β ι : Type*} [Fintype ι] (G H : Graph α β) [G.Finite] (hle : H ≤ G)
    (label : β → ι) (x : α) (hlow : H.degree x < Fintype.card ι) :
    ∃ i : ι, ∀ e, H.Inc e x → label e ≠ i := by
  classical
  let A := G.edgeFinset.filter (fun e => H.Inc e x)
  have hA : (A : Set β) = H.incidenceSet x := by
    ext e
    constructor
    · exact fun he => (Finset.mem_filter.mp he).2
    · intro he
      exact Finset.mem_filter.mpr ⟨Graph.mem_edgeFinset.mpr ((he.mono hle).edge_mem),he⟩
  have hcardA : A.card ≤ H.degree x := by
    have hh := H.ncard_incidenceSet_le_degree x
    rw [←hA,Set.ncard_coe_finset] at hh
    exact hh
  have hcard : (A.image label).card < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    exact (Finset.card_image_le.trans hcardA).trans_lt hlow
  have hnot : ¬ ∀ i : ι, i ∈ A.image label := by
    intro hall
    have hle : (Finset.univ : Finset ι).card ≤ (A.image label).card :=
      Finset.card_le_card (fun i _ => hall i)
    exact not_le_of_gt hcard hle
  obtain ⟨i,hi⟩ := not_forall.mp hnot
  refine ⟨i,fun e he heq => hi ?_⟩
  have heA : e ∈ A := by rw [←Finset.mem_coe, hA]; exact he
  exact Finset.mem_image.mpr ⟨e,heA,heq⟩

end MCWDClassification
