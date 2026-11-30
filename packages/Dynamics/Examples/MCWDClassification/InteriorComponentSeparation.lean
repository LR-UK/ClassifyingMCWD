module
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set
namespace MCWDClassification

/-- The topological separation argument of the existing
ComplexDynamics.connectedComponentIn_interior_eq_fatou, with its Fatou
set made a parameter. This permits use with the meromorphic Fatou set,
whose definition retains valid infinite orbits at poles. -/
theorem connectedComponentIn_interior_eq_of_frontier_compl
    {X : Type*} [TopologicalSpace X] {K F : Set X}
    (hK : IsClosed K) (hinter : interior K ⊆ F)
    (hfront : frontier K ⊆ Fᶜ) {z : X} (hz : z ∈ interior K) :
    connectedComponentIn (interior K) z = connectedComponentIn F z := by
  apply Subset.antisymm (connectedComponentIn_mono z hinter)
  have hsub : connectedComponentIn F z ⊆ interior K ∪ Kᶜ := by
    intro w hw
    have hwF := connectedComponentIn_subset F z hw
    by_cases hwK : w ∈ K
    · apply Or.inl
      by_contra hwi
      exact hfront ⟨hK.closure_eq.symm ▸ hwK, hwi⟩ hwF
    · exact Or.inr hwK
  have hdisj : Disjoint (interior K) Kᶜ :=
    disjoint_compl_right.mono_left interior_subset
  have hinside : connectedComponentIn F z ⊆ interior K :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hK.isOpen_compl hdisj hsub ⟨z, mem_connectedComponentIn (hinter hz), hz⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hinter hz)) hinside

end MCWDClassification
