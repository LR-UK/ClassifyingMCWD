module
public import MCWDClassification.TwoSidedCurveComponents
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Existing local frontier propagation extends along ANY connected
member of a closed plaqued carrier. The member need not be a Jordan curve.
This is the connected-clopen argument already used for two-sided curves,
retaining the actual member and actual complementary component. -/
theorem connected_member_subset_component_frontier_of_plaques
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U B : Set X} (hU : IsClosed U) (hB : IsConnected B) (hBU : B ⊆ U)
    (hP : ∀ a ∈ U,Nonempty (TwoSidedCurvePlaque U a)) {x : X}
    (hmeet : (B ∩ frontier (connectedComponentIn Uᶜ x)).Nonempty) :
    B ⊆ frontier (connectedComponentIn Uᶜ x) := by
  obtain ⟨a,haB,haF⟩ := hmeet
  let S : Set B := Subtype.val ⁻¹' frontier (connectedComponentIn Uᶜ x)
  have hclosed : IsClosed S := isClosed_frontier.preimage continuous_subtype_val
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨P⟩ := hP p (hBU p.property)
    have hprop := P.frontier_propagates hU hp
    exact Filter.mem_of_superset
      ((P.neighborhood_open.preimage continuous_subtype_val).mem_nhds P.mem_neighborhood)
      (fun y hy => hprop ⟨hBU y.property,hy⟩)
  let : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB.isPreconnected
  have heq : S = univ := by
    rcases isClopen_iff.mp (show IsClopen S from ⟨hclosed,hopen⟩) with he | he
    · have haS : (⟨a,haB⟩ : B) ∈ S := haF
      rw [he] at haS
      exact False.elim haS
    · exact he
  intro p hp
  exact (show (⟨p,hp⟩ : B) ∈ S from heq.symm ▸ mem_univ _)

/-- A closed, locally two-sided carrier covered by FINITELY many actual
connected members has FINITELY many complementary components. One fixed
plaque per member supplies two actual side anchors covering all components.
No finite-face, finite-dual-graph, genus-zero or Euler assertion is input. -/
theorem finite_complement_components_of_connected_plaqued_cover
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    (s : Finset (Set X)) (hclosed : ∀ B ∈ s,IsClosed B)
    (hconn : ∀ B ∈ s,IsConnected B)
    (hP : ∀ a ∈ (⋃ B ∈ s,B),Nonempty (TwoSidedCurvePlaque (⋃ B ∈ s,B) a)) :
    (connectedComponentIn (⋃ B ∈ s,B)ᶜ '' (⋃ B ∈ s,B)ᶜ).Finite := by
  classical
  let U := ⋃ B ∈ s,B
  have hU : IsClosed U := isClosed_biUnion_finset hclosed
  by_cases hn : U.Nonempty
  · let a (B : s) : X := Classical.choose (hconn B B.property).nonempty
    have ha (B : s) : a B ∈ B.val := Classical.choose_spec (hconn B B.property).nonempty
    have haU (B : s) : a B ∈ U := mem_iUnion₂.mpr ⟨B,B.property,ha B⟩
    let P (B : s) : TwoSidedCurvePlaque U (a B) := Classical.choice (hP (a B) (haU B))
    have hLn (B : s) : (P B).lower.Nonempty := by
      have hh := ((P B).approaches ⟨haU B,(P B).mem_neighborhood⟩).1
      obtain ⟨p,_,hp⟩ := mem_closure_iff.mp hh univ isOpen_univ (mem_univ _)
      exact ⟨p,hp⟩
    have hRn (B : s) : (P B).upper.Nonempty := by
      have hh := ((P B).approaches ⟨haU B,(P B).mem_neighborhood⟩).2
      obtain ⟨p,_,hp⟩ := mem_closure_iff.mp hh univ isOpen_univ (mem_univ _)
      exact ⟨p,hp⟩
    choose l hl using hLn
    choose r hr using hRn
    have hfinite : ((connectedComponentIn Uᶜ) '' (range l ∪ range r)).Finite :=
      ((finite_range l).union (finite_range r)).image _
    apply hfinite.subset
    rintro V ⟨x,hx,rfl⟩
    have hnon : (connectedComponentIn Uᶜ x).Nonempty := ⟨x,mem_connectedComponentIn hx⟩
    have hne : connectedComponentIn Uᶜ x ≠ univ := by
      obtain ⟨y,hy⟩ := hn
      intro he
      exact (connectedComponentIn_subset Uᶜ x (he.symm ▸ mem_univ y)) hy
    obtain ⟨b,hb⟩ := nonempty_frontier_iff.mpr ⟨hnon,hne⟩
    have hbU : b ∈ U := frontier_component_compl_subset hU x hb
    obtain ⟨B,hB,hbB⟩ := mem_iUnion₂.mp hbU
    have hwhole := connected_member_subset_component_frontier_of_plaques hU (hconn B hB)
      (fun y hy => mem_iUnion₂.mpr ⟨B,hB,hy⟩) hP ⟨b,hbB,hb⟩
    have haF : a ⟨B,hB⟩ ∈ frontier (connectedComponentIn Uᶜ x) := hwhole (ha ⟨B,hB⟩)
    rcases (P ⟨B,hB⟩).component_contains_one_side haF with hL | hR
    · exact ⟨l ⟨B,hB⟩,Or.inl ⟨⟨B,hB⟩,rfl⟩,(connectedComponentIn_eq (hL (hl ⟨B,hB⟩))).symm⟩
    · exact ⟨r ⟨B,hB⟩,Or.inr ⟨⟨B,hB⟩,rfl⟩,(connectedComponentIn_eq (hR (hr ⟨B,hB⟩))).symm⟩
  · have heq : U = ∅ := not_nonempty_iff_eq_empty.mp hn
    apply (finite_singleton (univ : Set X)).subset
    rintro V ⟨x,hx,rfl⟩
    change connectedComponentIn Uᶜ x ∈ ({univ} : Set (Set X))
    simp only [heq,compl_empty,connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ,mem_singleton_iff]

end MCWDClassification
