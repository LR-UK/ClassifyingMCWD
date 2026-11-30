module
public import MCWDClassification.PlaquedCarrierDualGraph
public import MCWDClassification.FiniteClosedCoverGraphConnected

@[expose] public section
noncomputable section
open Set Function
open scoped Topology Graph
namespace MCWDClassification

/-- The SAME finite native dual is connected on a nonempty connected
ambient carrier. Its exact previously constructed incidence identities
suffice: closures of actual complementary components form a finite closed
cover, and meeting closures have a common original carrier edge. Loops and
parallel edges are retained; there is no Euler/counting hypothesis. -/
theorem connected_dual_of_connected_plaqued_family
    {X ι : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [Nonempty X]
    (s : Finset ι) (B : ι → Set X) (hclosed : ∀ i ∈ s,IsClosed (B i))
    (hconn : ∀ i ∈ s,IsConnected (B i))
    (hP : ∀ a ∈ (⋃ i ∈ s,B i),Nonempty (TwoSidedCurvePlaque (⋃ i ∈ s,B i) a))
    (G : Graph (Set X) ι) [G.Finite]
    (hV : V(G) = connectedComponentIn (⋃ i ∈ s,B i)ᶜ '' (⋃ i ∈ s,B i)ᶜ)
    (hInc : ∀ i R,G.Inc i R ↔ i ∈ s ∧ R ∈ V(G) ∧ B i ⊆ frontier R) :
    G.Connected := by
  classical
  let U := ⋃ i ∈ s,B i
  have hU : IsClosed U := isClosed_biUnion_finset hclosed
  have hvertex (R : Set X) (hR : R ∈ V(G)) :
      ∃ p,p ∉ U ∧ connectedComponentIn Uᶜ p = R := by
    rw [hV] at hR
    exact hR
  have hcover : (⋃ R ∈ V(G),closure R) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      have hBU : B i ⊆ U := fun y hy => mem_iUnion₂.mpr ⟨i,hi,hy⟩
      obtain ⟨l,_,hl,_,hf,_,_⟩ := exists_component_sides_of_connected_plaqued_member
        hU (hconn i hi) hBU hP
      exact mem_iUnion₂.mpr ⟨connectedComponentIn Uᶜ l,hV.symm ▸ ⟨l,hl,rfl⟩,
        frontier_subset_closure (hf hxi)⟩
    · exact mem_iUnion₂.mpr ⟨connectedComponentIn Uᶜ x,hV.symm ▸ ⟨x,hx,rfl⟩,
        subset_closure (mem_connectedComponentIn hx)⟩
  apply Graph.connected_of_finite_closed_cover G closure
    (fun _ _ => isClosed_closure) ?_ hcover ?_
  · intro R hR
    obtain ⟨p,hp,rfl⟩ := hvertex R hR
    exact ⟨p,subset_closure (mem_connectedComponentIn hp)⟩
  · intro R hR S hS hmeet
    by_cases hRS : R = S
    · exact Or.inl hRS
    right
    obtain ⟨p,hp,hpR⟩ := hvertex R hR
    obtain ⟨q,hq,hqS⟩ := hvertex S hS
    obtain ⟨x,hxR,hxS⟩ := hmeet
    have hRopen : IsOpen R := hpR ▸ hU.isOpen_compl.connectedComponentIn
    have hSopen : IsOpen S := hqS ▸ hU.isOpen_compl.connectedComponentIn
    have hRU : R ⊆ Uᶜ := hpR ▸ connectedComponentIn_subset Uᶜ p
    have hSU : S ⊆ Uᶜ := hqS ▸ connectedComponentIn_subset Uᶜ q
    have hxU : x ∈ U := by
      by_contra hx
      have hxinR : x ∈ R := by
        by_contra hxnot
        have hxf : x ∈ frontier (connectedComponentIn Uᶜ p) := by
          rw [hpR,hRopen.frontier_eq]
          exact ⟨hxR,hxnot⟩
        exact hx (frontier_component_compl_subset hU p hxf)
      have hxinS : x ∈ S := by
        by_contra hxnot
        have hxf : x ∈ frontier (connectedComponentIn Uᶜ q) := by
          rw [hqS,hSopen.frontier_eq]
          exact ⟨hxS,hxnot⟩
        exact hx (frontier_component_compl_subset hU q hxf)
      have hxp : connectedComponentIn Uᶜ x = connectedComponentIn Uᶜ p :=
        (connectedComponentIn_eq (show x ∈ connectedComponentIn Uᶜ p from hpR.symm ▸ hxinR)).symm
      have hxq : connectedComponentIn Uᶜ x = connectedComponentIn Uᶜ q :=
        (connectedComponentIn_eq (show x ∈ connectedComponentIn Uᶜ q from hqS.symm ▸ hxinS)).symm
      exact hRS (hpR.symm.trans (hxp.symm.trans (hxq.trans hqS)))
    have hxfR : x ∈ frontier R := by
      rw [hRopen.frontier_eq]
      exact ⟨hxR,fun hh => hRU hh hxU⟩
    have hxfS : x ∈ frontier S := by
      rw [hSopen.frontier_eq]
      exact ⟨hxS,fun hh => hSU hh hxU⟩
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxU
    have hBU : B i ⊆ U := fun y hy => mem_iUnion₂.mpr ⟨i,hi,hy⟩
    have hBR : B i ⊆ frontier R := by
      have hh := connected_member_subset_component_frontier_of_plaques hU (hconn i hi) hBU hP
        ⟨x,hxi,hpR.symm ▸ hxfR⟩
      rwa [hpR] at hh
    have hBS : B i ⊆ frontier S := by
      have hh := connected_member_subset_component_frontier_of_plaques hU (hconn i hi) hBU hP
        ⟨x,hxi,hqS.symm ▸ hxfS⟩
      rwa [hqS] at hh
    have hRi : G.Inc i R := (hInc i R).mpr ⟨hi,hR,hBR⟩
    have hSi : G.Inc i S := (hInc i S).mpr ⟨hi,hS,hBS⟩
    obtain ⟨Z,hRZ⟩ := hRi
    have hSZ : S = Z := hSi.eq_of_isLink_of_ne_left hRZ (Ne.symm hRS)
    exact ⟨i,hSZ.symm ▸ hRZ⟩

end MCWDClassification


