module
public import MCWDClassification.ProperArcIncidentPointPropagation
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology Graph
namespace MCWDClassification

/-- Converse pointwise interpretation of the SAME native dual incidence.
An interior point on an incident original edge lies on the actual ambient
component frontier. This is the original subtype-frontier transport, not
an assumed side correspondence. -/
theorem proper_arc_dual_boundary_point_of_inc
    (H : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C)
    (F : Finset (Set Plane)) (Q : Graph (Set C) (Set Plane))
    (hQInc : ∀ B S,Q.Inc B S ↔ B ∈ F ∧ S ∈ V(Q) ∧
      (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S)
    {B : Set Plane} {x p : ℂ} (hx : x ∈ C \ K) (hpC : p ∈ C) (hpB : H p ∈ B)
    (hinc : Q.Inc B (connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C))) :
    p ∈ frontier (connectedComponentIn (C \ K) x) := by
  let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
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
  have hpFr : (⟨p,hpC⟩ : C) ∈ frontier S :=
    ((hQInc B S).mp hinc).2.2 ⟨H p,hpB,H.symm_apply_apply p⟩
  rw [hrel,←hC.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val] at hpFr
  exact hpFr
end MCWDClassification
