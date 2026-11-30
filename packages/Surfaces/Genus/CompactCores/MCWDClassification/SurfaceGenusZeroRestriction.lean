module
public import MCWDClassification.ProperSurfacePreimageComponents
public import MCWDClassification.SurfaceGenusZero
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Every component outside a nonempty closed set meets any open neighbourhood
of that set, when the ambient locally connected space is connected. -/
theorem component_compl_meets_open_neighborhood
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {C U : Set X}
    (hC : IsClosed C) (hne : C.Nonempty) (hU : IsOpen U) (hCU : C ⊆ U)
    {a : X} (ha : a ∈ Cᶜ) :
    (connectedComponentIn Cᶜ a ∩ U).Nonempty := by
  let A := connectedComponentIn Cᶜ a
  by_contra hn
  have hAU : A ⊆ Uᶜ := by
    intro x hx hxU
    exact hn ⟨x, hx, hxU⟩
  have hclAU : closure A ⊆ Uᶜ := closure_minimal hAU hU.isClosed_compl
  have hfr : frontier A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxC : x ∈ C := by
      simpa only [compl_compl] using
        frontier_open_component_subset_compl hC.isOpen_compl ha hx
    exact hclAU (frontier_subset_closure hx) (hCU hxC)
  have hAall : A = univ :=
    (isClopen_iff_frontier_eq_empty.mpr hfr).eq_univ ⟨a, mem_connectedComponentIn ha⟩
  obtain ⟨c, hc⟩ := hne
  have hcA : c ∈ A := hAall.symm ▸ mem_univ c
  exact connectedComponentIn_subset Cᶜ a hcA hc

/-- Connectedness of the complement in an open neighbourhood implies
connectedness of the full complement. This is the restriction step for the
separating-circle convention, without any numerical genus assumptions. -/
theorem isPreconnected_compl_of_open_neighborhood
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {C U : Set X}
    (hC : IsClosed C) (hne : C.Nonempty) (hU : IsOpen U) (hCU : C ⊆ U)
    (hc : IsPreconnected (U \ C)) : IsPreconnected Cᶜ := by
  rcases Set.eq_empty_or_nonempty Cᶜ with he | ⟨a, ha⟩
  · rw [he]
    exact isPreconnected_empty
  obtain ⟨u, huA, huU⟩ := component_compl_meets_open_neighborhood hC hne hU hCU ha
  have huC : u ∈ Cᶜ := connectedComponentIn_subset _ _ huA
  have hUA : U \ C ⊆ connectedComponentIn Cᶜ a := by
    have hs := hc.subset_connectedComponentIn (F := Cᶜ) ⟨huU, huC⟩ (fun _ hx => hx.2)
    rw [← connectedComponentIn_eq huA] at hs
    exact hs
  have heq : Cᶜ = connectedComponentIn Cᶜ a := by
    apply Subset.antisymm _ (connectedComponentIn_subset _ _)
    intro b hb
    obtain ⟨v, hvB, hvU⟩ := component_compl_meets_open_neighborhood hC hne hU hCU hb
    have hvC : v ∈ Cᶜ := connectedComponentIn_subset _ _ hvB
    have he := (connectedComponentIn_eq (hUA ⟨hvU, hvC⟩)).trans
      (connectedComponentIn_eq hvB).symm
    rw [he]
    exact mem_connectedComponentIn hb
  exact heq.symm ▸ isPreconnected_connectedComponentIn

/-- The separating-circle genus-zero property restricts to open subspaces.
This concerns open surfaces, not the boundary circles of a compact core. -/
theorem SurfaceGenusZero.of_open_subspace
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [T2Space X]
    (hX : SurfaceGenusZero X) {U : Set X} (hU : IsOpen U) :
    SurfaceGenusZero U := by
  intro C hJ hc
  let C' : Set X := Subtype.val '' C
  have hJ' : TauCeti.IsJordanCurve C' :=
    hJ.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  have hC'U : C' ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have he : Subtype.val '' Cᶜ = U \ C' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hy (Subtype.val_injective he ▸ hz)
    · rintro ⟨hxU, hxC⟩
      refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      intro hx
      exact hxC ⟨⟨x, hxU⟩, hx, rfl⟩
  have hlocal : IsPreconnected (U \ C') := by
    rw [← he]
    exact hc.image Subtype.val continuous_subtype_val.continuousOn
  exact hX C' hJ' (isPreconnected_compl_of_open_neighborhood hJ'.isClosed
    hJ'.isConnected.nonempty hU hC'U hlocal)

#print axioms component_compl_meets_open_neighborhood
#print axioms isPreconnected_compl_of_open_neighborhood
#print axioms SurfaceGenusZero.of_open_subspace
end MCWDClassification
