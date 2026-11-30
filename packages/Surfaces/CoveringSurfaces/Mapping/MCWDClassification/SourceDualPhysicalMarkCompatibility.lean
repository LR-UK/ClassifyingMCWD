module
public import MCWDClassification.SourceDualPhysicalPieceWeights
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- A given mark in the SAME physical piece recovers exactly its native
source-dual component label. This lets the actual area dictionary's marks
and the actual boundary/edge-weight dictionary use one vertex, without
choosing a different graph or assuming a label compatibility. -/
theorem source_dual_component_eq_of_physical_mark
    {X : Type*} [TopologicalSpace X] {C K : Set X} (R : Set C)
    (x : X) (hx : x ∈ C \ K)
    (hphysical : connectedComponentIn (C \ K) x = (Subtype.val : C → X) '' R) :
    connectedComponentIn ((Subtype.val : C → X) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C) = R := by
  apply Subtype.val_injective.image_injective
  have hpre : (Subtype.val : C → X) ⁻¹' (C \ K) = ((Subtype.val : C → X) ⁻¹' K)ᶜ := by
    ext y
    exact and_iff_right y.property
  have himage : (Subtype.val : C → X) ''
      connectedComponentIn ((Subtype.val : C → X) ⁻¹' (C \ K)) (⟨x,hx.1⟩ : C) =
        connectedComponentIn (C \ K) x := image_subtype_connectedComponentIn sdiff_subset hx
  rw [hpre] at himage
  exact himage.trans hphysical
end MCWDClassification
