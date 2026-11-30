module
public import MCWDClassification.RegularJordanPreimageComponents

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Retain the actual component identity in the finite indexed closed-family
argument, without replacing it by a cardinality statement. -/
theorem connectedComponentIn_finite_indexed_closed_family
    {X ι : Type*} [TopologicalSpace X] [Finite ι] (A : ι → Set X)
    (hclosed : ∀ i, IsClosed (A i)) (hconn : ∀ i, IsPreconnected (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (i : ι) {x : X} (hx : x ∈ A i) :
    connectedComponentIn (⋃ j, A j) x = A i := by
  classical
  let := Fintype.ofFinite ι
  let s : Finset (Set X) := Finset.univ.image A
  have hU : (⋃ B ∈ s, B) = ⋃ j, A j := by
    ext y
    simp only [s, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_univ, true_and]
    aesop
  rw [← hU]
  apply connectedComponentIn_finite_disjoint_closed_family s
  · intro B hB
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact hclosed j
  · intro B hB
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact hconn j
  · intro B hB D hD hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hD
    exact hdis (fun h => hne (congrArg A h))
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · exact hx

end MCWDClassification
