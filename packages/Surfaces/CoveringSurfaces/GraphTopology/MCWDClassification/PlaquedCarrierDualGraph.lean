module
public import MCWDClassification.FinitePlaquedCurveComplement
public import Schoenflies.Graph.Degree

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology Graph
namespace MCWDClassification

/-- A connected member of a genuine two-sided carrier has two ACTUAL
adjacent component sides, possibly the SAME component. All components
having that member in their frontier are exactly these two choices. -/
theorem exists_component_sides_of_connected_plaqued_member
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U B : Set X} (hU : IsClosed U) (hB : IsConnected B) (hBU : B ⊆ U)
    (hP : ∀ a ∈ U,Nonempty (TwoSidedCurvePlaque U a)) :
    ∃ l r : X,l ∉ U ∧ r ∉ U ∧
      B ⊆ frontier (connectedComponentIn Uᶜ l) ∧
      B ⊆ frontier (connectedComponentIn Uᶜ r) ∧
      ∀ x ∉ U,(B ⊆ frontier (connectedComponentIn Uᶜ x) ↔
        connectedComponentIn Uᶜ x = connectedComponentIn Uᶜ l ∨
        connectedComponentIn Uᶜ x = connectedComponentIn Uᶜ r) := by
  obtain ⟨a,ha⟩ := hB.nonempty
  obtain ⟨P⟩ := hP a (hBU ha)
  have hcl := P.approaches ⟨hBU ha,P.mem_neighborhood⟩
  obtain ⟨l,_,hl⟩ := mem_closure_iff.mp hcl.1 univ isOpen_univ (mem_univ _)
  obtain ⟨r,_,hr⟩ := mem_closure_iff.mp hcl.2 univ isOpen_univ (mem_univ _)
  have hLU : P.lower ⊆ Uᶜ := by
    intro x hx
    have hh : x ∈ P.lower ∪ P.upper := Or.inl hx
    rw [P.union_eq] at hh
    exact hh.2
  have hRU : P.upper ⊆ Uᶜ := by
    intro x hx
    have hh : x ∈ P.lower ∪ P.upper := Or.inr hx
    rw [P.union_eq] at hh
    exact hh.2
  have hLl := P.lower_connected.subset_connectedComponentIn hl hLU
  have hRr := P.upper_connected.subset_connectedComponentIn hr hRU
  have haL : a ∈ frontier (connectedComponentIn Uᶜ l) := by
    rw [hU.isOpen_compl.connectedComponentIn.frontier_eq]
    exact ⟨closure_mono hLl hcl.1,fun hh => connectedComponentIn_subset Uᶜ l hh (hBU ha)⟩
  have haR : a ∈ frontier (connectedComponentIn Uᶜ r) := by
    rw [hU.isOpen_compl.connectedComponentIn.frontier_eq]
    exact ⟨closure_mono hRr hcl.2,fun hh => connectedComponentIn_subset Uᶜ r hh (hBU ha)⟩
  have hBL := connected_member_subset_component_frontier_of_plaques hU hB hBU hP ⟨a,ha,haL⟩
  have hBR := connected_member_subset_component_frontier_of_plaques hU hB hBU hP ⟨a,ha,haR⟩
  refine ⟨l,r,hLU hl,hRU hr,hBL,hBR,?_⟩
  intro x _
  constructor
  · intro hfront
    rcases P.component_contains_one_side (hfront ha) with hL | hR
    · exact Or.inl (connectedComponentIn_eq (hL hl))
    · exact Or.inr (connectedComponentIn_eq (hR hr))
  · rintro (heq | heq)
    · rwa [heq]
    · rwa [heq]

/-- Construct the ACTUAL finite dual adjacency graph: vertices are the
actual complementary components, edge names are the original finite
carrier indices, and incidence is EXACTLY containment of that connected
carrier in the component frontier. Loop and parallel-edge semantics are
retained. No finite-vertex/dual/incidence/Euler conclusion is assumed. -/
theorem exists_finite_dual_of_connected_plaqued_family
    {X ι : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    (s : Finset ι) (B : ι → Set X) (hclosed : ∀ i ∈ s,IsClosed (B i))
    (hconn : ∀ i ∈ s,IsConnected (B i))
    (hP : ∀ a ∈ (⋃ i ∈ s,B i),Nonempty (TwoSidedCurvePlaque (⋃ i ∈ s,B i) a)) :
    ∃ G : Graph (Set X) ι,G.Finite ∧
      V(G) = connectedComponentIn (⋃ i ∈ s,B i)ᶜ '' (⋃ i ∈ s,B i)ᶜ ∧
      E(G) = (s : Set ι) ∧
      ∀ i R,G.Inc i R ↔ i ∈ s ∧ R ∈ V(G) ∧ B i ⊆ frontier R := by
  classical
  let U := ⋃ i ∈ s,B i
  let F := s.image B
  have hUnion : (⋃ A ∈ F,A) = U := by
    ext x
    simp only [F,Finset.mem_image,mem_iUnion,exists_prop]
    aesop
  have hclosedF : ∀ A ∈ F,IsClosed A := by
    intro A hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    exact hclosed i hi
  have hconnF : ∀ A ∈ F,IsConnected A := by
    intro A hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    exact hconn i hi
  have hU : IsClosed U := hUnion ▸ isClosed_biUnion_finset hclosedF
  have hVF : (connectedComponentIn Uᶜ '' Uᶜ).Finite := by
    have hPF : ∀ a ∈ (⋃ A ∈ F,A),Nonempty (TwoSidedCurvePlaque (⋃ A ∈ F,A) a) := by
      rw [hUnion]
      exact hP
    have hh := finite_complement_components_of_connected_plaqued_cover F hclosedF hconnF hPF
    rwa [hUnion] at hh
  have hsides (i : s) := exists_component_sides_of_connected_plaqued_member hU (hconn i i.property)
    (fun x hx => mem_iUnion₂.mpr ⟨i,i.property,hx⟩) hP
  choose l r hl hr hLf hRf hchar using hsides
  let L (i : ι) : Set X := if hi : i ∈ s then connectedComponentIn Uᶜ (l ⟨i,hi⟩) else ∅
  let R (i : ι) : Set X := if hi : i ∈ s then connectedComponentIn Uᶜ (r ⟨i,hi⟩) else ∅
  have hLV (i : ι) (hi : i ∈ s) : L i ∈ connectedComponentIn Uᶜ '' Uᶜ := by
    simp only [L,dite_eq_left hi]
    exact ⟨l ⟨i,hi⟩,hl ⟨i,hi⟩,rfl⟩
  have hRV (i : ι) (hi : i ∈ s) : R i ∈ connectedComponentIn Uᶜ '' Uᶜ := by
    simp only [R,dite_eq_left hi]
    exact ⟨r ⟨i,hi⟩,hr ⟨i,hi⟩,rfl⟩
  let G : Graph (Set X) ι := {
    vertexSet := connectedComponentIn Uᶜ '' Uᶜ
    edgeSet := s
    IsLink i A D := i ∈ s ∧ ((A = L i ∧ D = R i) ∨ (A = R i ∧ D = L i))
    isLink_symm := by
      intro i hi
      constructor
      · intro A D h
        exact ⟨hi,h.2.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩
    eq_or_eq_of_isLink_of_isLink := by
      intro i A D P Q h h'
      rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases h'.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    edge_mem_iff_exists_isLink := by
      intro i
      exact ⟨fun hi => ⟨L i,R i,hi,Or.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,hi,_⟩ => hi⟩
    left_mem_of_isLink := by
      intro i A D h
      rcases h.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact hLV i h.1
      · exact hRV i h.1 }
  have hinc (i : ι) (A : Set X) : G.Inc i A ↔ i ∈ s ∧ (A = L i ∨ A = R i) := by
    constructor
    · rintro ⟨D,hi,h⟩
      exact ⟨hi,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    · rintro ⟨hi,h|h⟩
      · exact ⟨R i,hi,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨L i,hi,Or.inr ⟨h,rfl⟩⟩
  refine ⟨G,⟨hVF,s.finite_toSet⟩,rfl,rfl,?_⟩
  intro i A
  rw [hinc]
  constructor
  · rintro ⟨hi,h|h⟩
    · refine ⟨hi,h.symm ▸ hLV i hi,?_⟩
      rw [h]
      simpa only [L,dite_eq_left hi] using hLf ⟨i,hi⟩
    · refine ⟨hi,h.symm ▸ hRV i hi,?_⟩
      rw [h]
      simpa only [R,dite_eq_left hi] using hRf ⟨i,hi⟩
  · rintro ⟨hi,hA,hfront⟩
    obtain ⟨x,hx,hxA⟩ := hA
    have hh := (hchar ⟨i,hi⟩ x hx).mp (hxA.symm ▸ hfront)
    refine ⟨hi,?_⟩
    simpa only [L,R,dite_eq_left hi,hxA] using hh

end MCWDClassification

