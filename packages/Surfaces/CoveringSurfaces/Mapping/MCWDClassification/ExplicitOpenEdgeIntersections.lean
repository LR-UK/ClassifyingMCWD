module
public import MCWDClassification.ClosedArcVertexIntersections

@[expose] public section
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- A preconnected set avoiding the frontier of an OPEN edge cannot leave
that edge after meeting it. No carrier-interior identity is used. -/
theorem preconnected_subset_open_edge_of_avoiding_frontier
    {K : Type*} [TopologicalSpace K] {S O : Set K}
    (hS : IsPreconnected S) (hO : IsOpen O)
    (havoid : Disjoint S (frontier O)) (hmeet : (S ∩ O).Nonempty) : S ⊆ O := by
  have hsub : S ⊆ O ∪ (closure O)ᶜ := by
    intro x hx
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · right
      intro hxcl
      exact disjoint_left.mp havoid hx (by rw [hO.frontier_eq]; exact ⟨hxcl,hxO⟩)
  exact hS.subset_left_of_subset_union hO isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub hmeet

/-- Explicit open edges with frontiers in the common vertex set are equal
or disjoint, even when a true carrier endpoint belongs to ambient interior
of its closed carrier. -/
theorem explicit_open_edges_eq_or_disjoint
    {K : Type*} [TopologicalSpace K] {O P V : Set K}
    (hO : IsOpen O) (hP : IsOpen P)
    (hcO : IsPreconnected O) (hcP : IsPreconnected P)
    (hfO : frontier O ⊆ V) (hfP : frontier P ⊆ V)
    (hvO : Disjoint O V) (hvP : Disjoint P V) : O = P ∨ Disjoint O P := by
  by_cases hmeet : (O ∩ P).Nonempty
  · left
    exact Subset.antisymm
      (preconnected_subset_open_edge_of_avoiding_frontier hcO hP (hvO.mono_right hfP) hmeet)
      (preconnected_subset_open_edge_of_avoiding_frontier hcP hO (hvP.mono_right hfO)
        (by simpa only [inter_comm] using hmeet))
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmeet))

/-- The designated open edge is recovered from its ACTUAL closure carrier
by deleting the vertices, rather than taking ambient interior of the carrier. -/
theorem explicit_open_edge_eq_closure_sdiff_vertices
    {K : Type*} [TopologicalSpace K] {O V : Set K}
    (hO : IsOpen O) (hfO : frontier O ⊆ V) (hvO : Disjoint O V) :
    O = closure O \ V := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨subset_closure hx,fun hv => disjoint_left.mp hvO hx hv⟩
  · intro x hx
    by_contra hn
    exact hx.2 (hfO (by rw [hO.frontier_eq]; exact ⟨hx.1,hn⟩))

/-- ACTUAL closure carriers of explicit open edges are equal or intersect
only at vertices. The closures themselves are retained verbatim. -/
theorem explicit_open_edge_closures_eq_or_inter_subset_vertices
    {K : Type*} [TopologicalSpace K] {O P V : Set K}
    (hO : IsOpen O) (hP : IsOpen P)
    (hcO : IsPreconnected O) (hcP : IsPreconnected P)
    (hfO : frontier O ⊆ V) (hfP : frontier P ⊆ V)
    (hvO : Disjoint O V) (hvP : Disjoint P V) :
    closure O = closure P ∨ closure O ∩ closure P ⊆ V := by
  rcases explicit_open_edges_eq_or_disjoint hO hP hcO hcP hfO hfP hvO hvP with heq | hdis
  · exact Or.inl (congrArg closure heq)
  · right
    intro x hx
    by_contra hxV
    have hxO : x ∈ O := (explicit_open_edge_eq_closure_sdiff_vertices hO hfO hvO).symm ▸ ⟨hx.1,hxV⟩
    have hxP : x ∈ P := (explicit_open_edge_eq_closure_sdiff_vertices hP hfP hvP).symm ▸ ⟨hx.2,hxV⟩
    exact disjoint_left.mp hdis hxO hxP

end MCWDClassification

