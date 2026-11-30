module
public import MCWDClassification.AnalyticPlaquesWithinOpen
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Actual relative source component sets transport EXACTLY under the
original subtype map; no component bijection is assumed. -/
theorem image_subtype_component_range
    {X : Type*} [TopologicalSpace X] {C S : Set X} (hSC : S ⊆ C) :
    (fun R : Set C => (Subtype.val : C → X) '' R) ''
        (connectedComponentIn ((Subtype.val : C → X) ⁻¹' S) '' ((Subtype.val : C → X) ⁻¹' S)) =
      connectedComponentIn S '' S := by
  ext R
  constructor
  · rintro ⟨T,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x.val,hx,(image_subtype_connectedComponentIn hSC hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨connectedComponentIn ((Subtype.val : C → X) ⁻¹' S) (⟨x,hSC hx⟩ : C),
      ⟨⟨x,hSC hx⟩,hx,rfl⟩,image_subtype_connectedComponentIn hSC hx⟩

/-- Native source-relative component labels and physical source pieces
have the SAME extended cardinality, without finiteness assumptions. -/
theorem subtype_component_range_encard
    {X : Type*} [TopologicalSpace X] {C S : Set X} (hSC : S ⊆ C) :
    (connectedComponentIn ((Subtype.val : C → X) ⁻¹' S) ''
      ((Subtype.val : C → X) ⁻¹' S)).encard = (connectedComponentIn S '' S).encard := by
  rw [← image_subtype_component_range hSC]
  exact (Subtype.val_injective.image_injective.encard_image _).symm

/-- Physical component-set ranges transport exactly under the ORIGINAL
coordinate homeomorphism, not an independently selected piece family. -/
theorem _root_.Homeomorph.image_component_range
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) :
    (fun R : Set X => e '' R) '' (connectedComponentIn S '' S) =
      connectedComponentIn (e '' S) '' (e '' S) := by
  ext R
  constructor
  · rintro ⟨T,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨e x,mem_image_of_mem e hx,(e.image_connectedComponentIn hx).symm⟩
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨connectedComponentIn S x,⟨x,hx,rfl⟩,e.image_connectedComponentIn hx⟩

/-- Exact original-coordinate component count, finite or infinite. -/
theorem _root_.Homeomorph.component_range_encard
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) :
    (connectedComponentIn S '' S).encard =
      (connectedComponentIn (e '' S) '' (e '' S)).encard := by
  rw [← e.image_component_range S]
  exact (e.injective.image_injective.encard_image _).symm

/-- The source-relative labels used by the actual dual have EXACTLY the
same physical cut-piece count. Natural counts are used only after their
separate actual finiteness proof, not to hide infinite components. -/
theorem relative_cut_component_ncard
    {X : Type*} [TopologicalSpace X] (C K : Set X) :
    (connectedComponentIn ((Subtype.val : C → X) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → X) ⁻¹' K)ᶜ).ncard =
      (connectedComponentIn (C \ K) '' (C \ K)).ncard := by
  have hpre : (Subtype.val : C → X) ⁻¹' (C \ K) = ((Subtype.val : C → X) ⁻¹' K)ᶜ := by
    ext x
    change (x.val ∈ C ∧ x.val ∉ K) ↔ x.val ∉ K
    exact and_iff_right x.property
  have hcard := subtype_component_range_encard (show C \ K ⊆ C from sdiff_subset)
  rw [hpre] at hcard
  exact congrArg ENat.toNat hcard

end MCWDClassification

