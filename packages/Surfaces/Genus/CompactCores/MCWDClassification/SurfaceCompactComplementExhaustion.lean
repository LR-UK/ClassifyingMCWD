module
/- The compact-frontier closed-cover assembly and the original
component-meeting argument from SurfaceGenusZeroRestriction. -/
public import MCWDClassification.SurfaceClosedCoverPort
public import MCWDClassification.SurfaceGenusZeroRestriction
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- A closed connected connector containing the frontier of an open
set retains a preconnected part of an already preconnected complement. -/
theorem isPreconnected_closed_neighborhood_union_connector_sdiff
    {X : Type*} [TopologicalSpace X] {C U B : Set X}
    (hU : IsOpen U) (hB : IsClosed B) (hBc : IsPreconnected B)
    (hBC : B ⊆ Cᶜ) (hfrontier : frontier U ⊆ B)
    (hc : IsPreconnected Cᶜ) :
    IsPreconnected ((closure U ∪ B) \ C) := by
  let A : Set ↥(Cᶜ) := (Subtype.val : ↥(Cᶜ) → X) ⁻¹' (closure U ∪ B)
  let D : Set ↥(Cᶜ) := (Subtype.val : ↥(Cᶜ) → X) ⁻¹' (Uᶜ ∪ B)
  have hA : IsClosed A := (isClosed_closure.union hB).preimage continuous_subtype_val
  have hD : IsClosed D := (hU.isClosed_compl.union hB).preimage continuous_subtype_val
  have hcover : A ∪ D = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ U
    · exact Or.inl (Or.inl (subset_closure hx))
    · exact Or.inr (Or.inl hx)
  have hmeet : A ∩ D = (Subtype.val : ↥(Cᶜ) → X) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨hxA, hxD⟩
      rcases hxA with hxA | hxB
      · rcases hxD with hxD | hxB
        · apply hfrontier
          exact ⟨hxA, by rwa [hU.interior_eq]⟩
        · exact hxB
      · exact hxB
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  have hunion : IsPreconnected (A ∪ D) := by
    rw [hcover]
    let : PreconnectedSpace ↥(Cᶜ) := Subtype.preconnectedSpace hc
    exact isPreconnected_univ
  have hintersection : IsPreconnected (A ∩ D) := by
    rw [hmeet]
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hBC]
    exact hBc
  have hAc := DifferentialGeometry.Topology.isPreconnected_left_of_isClosed_union
    hA hD hunion hintersection
  have himage : (Subtype.val : ↥(Cᶜ) → X) '' A = (closure U ∪ B) \ C := by
    rw [Subtype.image_preimage_coe]
    ext x
    exact and_comm
  rw [← himage]
  exact hAc.image Subtype.val continuous_subtype_val.continuousOn

/-- The existing component-meeting proof only needs a preconnected
superset of the local complement, still avoiding the closed set. -/
theorem isPreconnected_compl_of_open_neighborhood_and_preconnected_carrier
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {C U A : Set X}
    (hC : IsClosed C) (hne : C.Nonempty) (hU : IsOpen U) (hCU : C ⊆ U)
    (hA : IsPreconnected A) (hUA : U \ C ⊆ A) (hAC : A ⊆ Cᶜ) :
    IsPreconnected Cᶜ := by
  rcases Set.eq_empty_or_nonempty Cᶜ with he | ⟨a, ha⟩
  · rw [he]
    exact isPreconnected_empty
  obtain ⟨u, huA, huU⟩ := component_compl_meets_open_neighborhood hC hne hU hCU ha
  have huC : u ∈ Cᶜ := connectedComponentIn_subset _ _ huA
  have hAA : A ⊆ connectedComponentIn Cᶜ a := by
    have hs := hA.subset_connectedComponentIn (F := Cᶜ) (hUA ⟨huU, huC⟩) hAC
    rw [← connectedComponentIn_eq huA] at hs
    exact hs
  have hUA' : U \ C ⊆ connectedComponentIn Cᶜ a := hUA.trans hAA
  have heq : Cᶜ = connectedComponentIn Cᶜ a := by
    apply Subset.antisymm _ (connectedComponentIn_subset _ _)
    intro b hb
    obtain ⟨v, hvB, hvU⟩ := component_compl_meets_open_neighborhood hC hne hU hCU hb
    have hvC : v ∈ Cᶜ := connectedComponentIn_subset _ _ hvB
    have he := (connectedComponentIn_eq (hUA' ⟨hvU, hvC⟩)).trans
      (connectedComponentIn_eq hvB).symm
    rw [he]
    exact mem_connectedComponentIn hb
  exact heq.symm ▸ isPreconnected_connectedComponentIn

end MCWDClassification
#print axioms MCWDClassification.isPreconnected_closed_neighborhood_union_connector_sdiff
#print axioms MCWDClassification.isPreconnected_compl_of_open_neighborhood_and_preconnected_carrier
