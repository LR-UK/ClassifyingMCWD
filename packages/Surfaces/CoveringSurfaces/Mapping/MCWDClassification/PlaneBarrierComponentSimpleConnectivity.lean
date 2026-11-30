module
public import MCWDClassification.OriginalBoundaryForestComplement
@[expose] public section
noncomputable section
open Set Function Schoenflies Bornology
namespace MCWDClassification

/-- The existing component-level full-filling criterion applies to the
SAME native plane components, through the fixed Euclidean isometry. No
Jordan closure or component classification is an input. -/
theorem plane_component_compl_closed_connected_unbounded_simply_connected
    {S : Set Plane} (hS : IsClosed S) (hSc : IsPreconnected S)
    (hSu : ¬ IsBounded S) {x : Plane} (hx : x ∉ S) :
    IsSimplyConnected (connectedComponentIn Sᶜ x) := by
  let e := LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv
  let H : Plane ≃ₜ ℂ := e.toHomeomorph
  have hClosed : IsClosed (H '' S) := H.isClosedMap _ hS
  have hPre : IsPreconnected (H '' S) := hSc.image H H.continuous.continuousOn
  have hUnb : ¬ IsBounded (H '' S) := by
    intro h
    have hh := e.symm.isometry.lipschitzWith.isBounded_image h
    have he : e.symm '' (H '' S) = S := by
      change H.symm '' (H '' S) = S
      exact H.symm_image_image S
    rw [he] at hh
    exact hSu hh
  have hxH : H x ∉ H '' S := by
    rintro ⟨y,hy,he⟩
    exact hx (H.injective he ▸ hy)
  have hh := isSimplyConnected_component_compl_of_closed_connected_unbounded
    hClosed hPre hUnb (H x) hxH
  apply H.isSimplyConnected_image.mp
  rw [H.image_connectedComponentIn hx,H.image_compl]
  exact hh

end MCWDClassification
