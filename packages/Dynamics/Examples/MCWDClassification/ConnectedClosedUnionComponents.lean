module
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
open Set
namespace MCWDClassification

/-- A connected closed member of a disjoint closed two-set union is an
entire connected component of that union. Used for old and partner holes
in the source induction of Proposition 7.1. -/
theorem connectedComponentIn_union_disjoint_closed
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hconn : IsPreconnected A) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = A := by
  have hsub : connectedComponentIn (A ∪ B) x ⊆ A ∪ B := connectedComponentIn_subset _ _
  have hxC : x ∈ connectedComponentIn (A ∪ B) x :=
    mem_connectedComponentIn (Or.inl hx)
  apply Subset.antisymm
  · intro z hz
    rcases hsub hz with hzA | hzB
    · exact hzA
    · obtain ⟨w, hw, hwA, hwB⟩ := isPreconnected_closed_iff.mp
        (isPreconnected_connectedComponentIn (F := A ∪ B) (x := x)) A B hA hB hsub
        ⟨x, hxC, hx⟩ ⟨z, hz, hzB⟩
      exact (disjoint_left.mp hdis hwA hwB).elim
  · exact hconn.subset_connectedComponentIn hx subset_union_left

end MCWDClassification
