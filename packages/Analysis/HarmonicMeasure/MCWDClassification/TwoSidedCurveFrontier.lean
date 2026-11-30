module
public import MCWDClassification.SurfaceGenusZero
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Local two-sided data for an embedded regular curve. The two open
plaques fill the complement of the curve in a neighbourhood; both approach
every curve point in that neighbourhood. This is local coordinate data,
not a global separating property. -/
structure TwoSidedCurvePlaque {X : Type*} [TopologicalSpace X] (C : Set X) (a : X) where
  neighborhood : Set X
  lower : Set X
  upper : Set X
  neighborhood_open : IsOpen neighborhood
  mem_neighborhood : a ∈ neighborhood
  lower_open : IsOpen lower
  upper_open : IsOpen upper
  lower_connected : IsPreconnected lower
  upper_connected : IsPreconnected upper
  disjoint : Disjoint lower upper
  union_eq : lower ∪ upper = neighborhood \ C
  approaches : C ∩ neighborhood ⊆ closure lower ∩ closure upper

/-- Components off a closed set have no frontier in its open complement
in a locally connected space. -/
theorem frontier_component_compl_subset
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {C : Set X} (hC : IsClosed C) (p : X) :
    frontier (connectedComponentIn Cᶜ p) ⊆ C := by
  intro x hx
  by_contra hxC
  obtain ⟨V, hVC, hV, hxV, hcV⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance
      x Cᶜ (hC.isOpen_compl.mem_nhds hxC)
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp (frontier_subset_closure hx) V hV hxV
  have hs := hcV.isPreconnected.subset_connectedComponentIn hyV hVC
  have he := connectedComponentIn_eq hyU
  have hxU : x ∈ connectedComponentIn Cᶜ p := he.symm ▸ hs hxV
  exact hx.2 (hC.isOpen_compl.connectedComponentIn.interior_eq.symm ▸ hxU)

/-- If a complementary component approaches one point of a two-sided local
plaque, its frontier contains the entire local segment of the curve. -/
theorem TwoSidedCurvePlaque.frontier_propagates
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {C : Set X} (hC : IsClosed C) {p a : X}
    (P : TwoSidedCurvePlaque C a)
    (ha : a ∈ frontier (connectedComponentIn Cᶜ p)) :
    C ∩ P.neighborhood ⊆ frontier (connectedComponentIn Cᶜ p) := by
  let U := connectedComponentIn Cᶜ p
  have hU : IsOpen U := hC.isOpen_compl.connectedComponentIn
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp (frontier_subset_closure ha)
    P.neighborhood P.neighborhood_open P.mem_neighborhood
  have hlow : P.lower ⊆ Cᶜ := by
    intro x hx
    have hx' : x ∈ P.lower ∪ P.upper := Or.inl hx
    rw [P.union_eq] at hx'
    exact hx'.2
  have hupp : P.upper ⊆ Cᶜ := by
    intro x hx
    have hx' : x ∈ P.lower ∪ P.upper := Or.inr hx
    rw [P.union_eq] at hx'
    exact hx'.2
  have hside : P.lower ⊆ U ∨ P.upper ⊆ U := by
    have hyC : y ∉ C := connectedComponentIn_subset Cᶜ p hyU
    have hy : y ∈ P.lower ∪ P.upper := P.union_eq.symm ▸ ⟨hyV, hyC⟩
    have he := connectedComponentIn_eq hyU
    rcases hy with hy | hy
    · apply Or.inl
      change P.lower ⊆ connectedComponentIn Cᶜ p
      rw [he]
      exact P.lower_connected.subset_connectedComponentIn hy hlow
    · apply Or.inr
      change P.upper ⊆ connectedComponentIn Cᶜ p
      rw [he]
      exact P.upper_connected.subset_connectedComponentIn hy hupp
  intro x hx
  have hxcl : x ∈ closure U := by
    rcases hside with hl | hr
    · exact closure_mono hl (P.approaches hx).1
    · exact closure_mono hr (P.approaches hx).2
  rw [hU.frontier_eq]
  exact ⟨hxcl, fun hxU => connectedComponentIn_subset Cᶜ p hxU hx.1⟩

/-- A connected curve with genuine local two-sided plaques is the entire
frontier of each nonempty complementary component. This is the standard
local-to-global curve step needed before the finite-family separator. -/
theorem frontier_component_eq_of_two_sided_plaques
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {C : Set X} (hC : IsClosed C) (hcC : IsConnected C)
    (hplaque : ∀ a ∈ C, Nonempty (TwoSidedCurvePlaque C a))
    {p : X} (hp : p ∉ C) : frontier (connectedComponentIn Cᶜ p) = C := by
  let U := connectedComponentIn Cᶜ p
  have hsub : frontier U ⊆ C := frontier_component_compl_subset hC p
  have hUn : U.Nonempty := ⟨p, mem_connectedComponentIn hp⟩
  have hUniv : U ≠ univ := by
    obtain ⟨a, ha⟩ := hcC.nonempty
    intro he
    have haU : a ∈ U := by rw [he]; exact mem_univ a
    exact connectedComponentIn_subset Cᶜ p haU ha
  obtain ⟨a, ha⟩ := nonempty_frontier_iff.mpr ⟨hUn, hUniv⟩
  let T : Set C := Subtype.val ⁻¹' frontier U
  have hTclosed : IsClosed T := isClosed_frontier.preimage continuous_subtype_val
  have hTopen : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨P⟩ := hplaque x x.property
    have hprop := P.frontier_propagates hC hx
    exact Filter.mem_of_superset
      ((P.neighborhood_open.preimage continuous_subtype_val).mem_nhds P.mem_neighborhood)
      (fun y hy => hprop ⟨y.property, hy⟩)
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hcC.isPreconnected
  have hTuniv : T = univ := by
    rcases isClopen_iff.mp (show IsClopen T from ⟨hTclosed, hTopen⟩) with he | he
    · have haT : (⟨a, hsub ha⟩ : C) ∈ T := ha
      have hn : (⟨a, hsub ha⟩ : C) ∉ T := by rw [he]; simp
      exact False.elim (hn haT)
    · exact he
  apply Subset.antisymm hsub
  intro x hx
  exact (show (⟨x, hx⟩ : C) ∈ T from hTuniv.symm ▸ mem_univ _)

end MCWDClassification
