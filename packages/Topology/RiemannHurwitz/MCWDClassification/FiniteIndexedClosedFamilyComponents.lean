module
public import MCWDClassification.FiniteClosedFamilyComponentCardinality

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The indexed form of the checked finite closed-family component count.
Nonempty connected members and disjointness make the indexing injective. -/
theorem connectedComponents_card_finite_indexed_closed_family
    {X ι : Type*} [TopologicalSpace X] [Finite ι] (A : ι → Set X)
    (hclosed : ∀ i, IsClosed (A i)) (hconn : ∀ i, IsConnected (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ENat.card (ConnectedComponents ↥(⋃ i, A i)) = ENat.card ι := by
  classical
  let := Fintype.ofFinite ι
  have hi : Injective A := by
    intro i j he
    by_contra hne
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    exact Set.disjoint_left.mp (hdis hne) hx (he ▸ hx)
  let s : Finset (Set X) := Finset.univ.image A
  have hU : (⋃ B ∈ s, B) = ⋃ i, A i := by
    ext x
    simp only [s, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_univ, true_and]
    aesop
  have hc : ∀ B ∈ s, IsClosed B := by
    intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact hclosed i
  have hn : ∀ B ∈ s, IsConnected B := by
    intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact hconn i
  have hd : ∀ B ∈ s, ∀ D ∈ s, B ≠ D → Disjoint B D := by
    intro B hB D hD hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
    exact hdis (fun he => hne (congrArg A he))
  rw [← hU, connectedComponents_card_finite_disjoint_closed_family s hc hn hd]
  simp only [s, Finset.card_image_of_injective _ hi, Finset.card_univ,
    ENat.card_eq_coe_fintype_card]

end MCWDClassification