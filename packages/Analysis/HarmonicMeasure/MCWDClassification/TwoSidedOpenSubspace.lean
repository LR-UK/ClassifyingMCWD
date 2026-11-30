module
public import MCWDClassification.TwoSidedCurveComponents

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Restrict genuine local plaques lying inside an open subspace. -/
def TwoSidedCurvePlaque.on_open_subspace
    {X : Type*} [TopologicalSpace X] {C S : Set X} (hS : IsOpen S)
    {a : X} (ha : a ∈ S) (P : TwoSidedCurvePlaque C a)
    (hPS : P.neighborhood ⊆ S) :
    TwoSidedCurvePlaque ((Subtype.val : S → X) ⁻¹' C) (⟨a, ha⟩ : S) where
  neighborhood := Subtype.val ⁻¹' P.neighborhood
  lower := Subtype.val ⁻¹' P.lower
  upper := Subtype.val ⁻¹' P.upper
  neighborhood_open := P.neighborhood_open.preimage continuous_subtype_val
  mem_neighborhood := P.mem_neighborhood
  lower_open := P.lower_open.preimage continuous_subtype_val
  upper_open := P.upper_open.preimage continuous_subtype_val
  lower_connected := by
    have hLS : P.lower ⊆ S := by
      intro x hx
      have hx' : x ∈ P.lower ∪ P.upper := Or.inl hx
      rw [P.union_eq] at hx'
      exact hPS hx'.1
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hLS]
    exact P.lower_connected
  upper_connected := by
    have hRS : P.upper ⊆ S := by
      intro x hx
      have hx' : x ∈ P.lower ∪ P.upper := Or.inr hx
      rw [P.union_eq] at hx'
      exact hPS hx'.1
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hRS]
    exact P.upper_connected
  disjoint := P.disjoint.preimage Subtype.val
  union_eq := by rw [← preimage_union, P.union_eq, preimage_sdiff]
  approaches := by
    intro x hx
    have h := P.approaches ⟨hx.1, hx.2⟩
    have heL := hS.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val P.lower
    have heR := hS.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val P.upper
    exact ⟨heL ▸ h.1, heR ▸ h.2⟩

/-- Connectedness transfers to the subtype of a set containing the whole
connected curve. -/
theorem isConnected_subtype_preimage_of_subset
    {X : Type*} [TopologicalSpace X] {C S : Set X}
    (hC : IsConnected C) (hCS : C ⊆ S) :
    IsConnected ((Subtype.val : S → X) ⁻¹' C) := by
  constructor
  · obtain ⟨a, ha⟩ := hC.nonempty
    exact ⟨⟨a, hCS ha⟩, ha⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCS]
    exact hC.isPreconnected

/-- A complementary connected component in an open subspace maps into the
corresponding component in the ambient surface. -/
theorem subtype_component_compl_maps_into_ambient
    {X : Type*} [TopologicalSpace X] (C S : Set X) (a : S)
    (ha : (a : X) ∉ C) :
    Subtype.val '' connectedComponentIn ((Subtype.val : S → X) ⁻¹' C)ᶜ a ⊆
      connectedComponentIn Cᶜ (a : X) := by
  have hc : IsPreconnected (Subtype.val '' connectedComponentIn
      ((Subtype.val : S → X) ⁻¹' C)ᶜ a) :=
    isPreconnected_connectedComponentIn.image (Subtype.val : S → X)
      continuous_subtype_val.continuousOn
  apply hc.subset_connectedComponentIn
    (mem_image_of_mem Subtype.val (mem_connectedComponentIn ha))
  rintro x ⟨y, hy, rfl⟩
  exact connectedComponentIn_subset ((Subtype.val : S → X) ⁻¹' C)ᶜ a hy

end MCWDClassification

