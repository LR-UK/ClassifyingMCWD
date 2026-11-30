module
public import MCWDClassification.FiniteDisjointProperArcNetworks
@[expose] public section
noncomputable section
open Set Function Schoenflies Filter Topology
open scoped Topology Graph
namespace MCWDClassification
/-- ONE actual interior point of a proper source arc in a component
frontier forces the WHOLE relative arc into that frontier. Connected arc
geometry and genuine two-sided plaques derive propagation; no incidence
or whole-frontier containment is assumed. -/
theorem proper_arc_relative_frontier_propagates_from_point
    (H : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C) (hK : IsClosed K)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = H '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C)
    (haxis : ∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0)
    {B : Set Plane} (hB : B ∈ T) {x p : ℂ} (hx : x ∈ C \ K)
    (hpC : p ∈ C) (hpB : H p ∈ B)
    (hpfront : p ∈ frontier (connectedComponentIn (C \ K) x)) :
    (H.symm '' B) ∩ C ⊆ frontier (connectedComponentIn (C \ K) x) := by
  let : LocallyConnectedSpace C := hC.locallyConnectedSpace
  let U : Set C := (Subtype.val : C → ℂ) ⁻¹' K
  let Brel : Set C := (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B)
  let xS : C := ⟨x,hx.1⟩
  let pS : C := ⟨p,hpC⟩
  obtain ⟨hUnion,hgeom,hP⟩ := axis_proper_arc_relative_plaqued_cover H hC T hcover hcuts haxis
  have hUc : IsClosed U := hK.preimage continuous_subtype_val
  have hBconn : IsConnected Brel := (hgeom B hB).2
  have hBU : Brel ⊆ U := by
    intro y hy
    change y ∈ (Subtype.val : C → ℂ) ⁻¹' K
    rw [←hUnion]
    exact mem_iUnion₂.mpr ⟨B,hB,hy⟩
  have hPU : ∀ y ∈ U,Nonempty (TwoSidedCurvePlaque U y) := by
    change ∀ y ∈ (Subtype.val : C → ℂ) ⁻¹' K,Nonempty (TwoSidedCurvePlaque ((Subtype.val : C → ℂ) ⁻¹' K) y)
    rw [←hUnion]
    exact hP
  have hpre : (Subtype.val : C → ℂ) ⁻¹' (C \ K) = Uᶜ := by
    ext y
    exact and_iff_right y.property
  have himage : (Subtype.val : C → ℂ) '' connectedComponentIn Uᶜ xS =
      connectedComponentIn (C \ K) x := by
    rw [←hpre]
    exact image_subtype_connectedComponentIn sdiff_subset hx
  have hrel : connectedComponentIn Uᶜ xS =
      (Subtype.val : C → ℂ) ⁻¹' connectedComponentIn (C \ K) x := by
    rw [←himage]
    exact (preimage_image_eq _ Subtype.val_injective).symm
  have hfront : (Subtype.val : C → ℂ) ⁻¹' frontier (connectedComponentIn (C \ K) x) =
      frontier (connectedComponentIn Uᶜ xS) := by
    rw [hrel]
    exact hC.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val _
  have hpBr : pS ∈ Brel := ⟨H p,hpB,H.symm_apply_apply p⟩
  have hpFr : pS ∈ frontier (connectedComponentIn Uᶜ xS) := hfront ▸ hpfront
  have hwhole := connected_member_subset_component_frontier_of_plaques hUc hBconn hBU hPU ⟨pS,hpBr,hpFr⟩
  rintro y ⟨hyB,hyC⟩
  have hy : (⟨y,hyC⟩ : C) ∈ Brel := hyB
  have hfy := hwhole hy
  rw [←hfront] at hfy
  exact hfy
/-- The SAME actual dual component label is incident to the original
named arc whenever one genuine source-interior frontier point meets it. -/
theorem proper_arc_dual_inc_of_boundary_point
    (H : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C) (hK : IsClosed K)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = H '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C)
    (haxis : ∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0)
    (Q : Graph (Set C) (Set Plane))
    (hQV : V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ)
    (hQInc : ∀ B S,Q.Inc B S ↔ B ∈ T ∧ S ∈ V(Q) ∧
      (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S)
    {B : Set Plane} (hB : B ∈ T) {x p : ℂ} (hx : x ∈ C \ K)
    (hpC : p ∈ C) (hpB : H p ∈ B)
    (hpfront : p ∈ frontier (connectedComponentIn (C \ K) x)) :
    Q.Inc B (connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)) := by
  let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
  have hS : S ∈ V(Q) := hQV.symm ▸ ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  have hwhole := proper_arc_relative_frontier_propagates_from_point H hC hK T hcover hcuts haxis hB hx hpC hpB hpfront
  have hpre : (Subtype.val : C → ℂ) ⁻¹' (C \ K) = ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ := by
    ext y
    exact and_iff_right y.property
  have himage : (Subtype.val : C → ℂ) '' S = connectedComponentIn (C \ K) x := by
    change (Subtype.val : C → ℂ) '' connectedComponentIn _ _ = _
    rw [←hpre]
    exact image_subtype_connectedComponentIn sdiff_subset hx
  have hrel : S = (Subtype.val : C → ℂ) ⁻¹' connectedComponentIn (C \ K) x := by
    rw [←himage]
    exact (preimage_image_eq _ Subtype.val_injective).symm
  apply (hQInc B S).mpr
  refine ⟨hB,hS,?_⟩
  intro y hy
  rw [hrel,←hC.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val]
  exact hwhole ⟨hy,y.property⟩
end MCWDClassification
