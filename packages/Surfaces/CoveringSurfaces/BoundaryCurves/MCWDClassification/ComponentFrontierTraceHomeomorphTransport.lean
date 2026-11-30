module
public import MCWDClassification.CutComponentHomeomorphTransport
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification

/-- Preserve literal whole-cut boundary trace in BOTH labelled actual
components under one ambient homeomorphism. No new incidence is assumed
after transport and the physical carriers remain the same images. -/
theorem homeomorph_transport_two_component_frontier_trace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {U P : Set X} {l r : X} (hl : l ∈ U) (hr : r ∈ U)
    (hP : P ⊆ frontier (connectedComponentIn U l) ∩ frontier (connectedComponentIn U r)) :
    H '' P ⊆ frontier (connectedComponentIn (H '' U) (H l)) ∩
      frontier (connectedComponentIn (H '' U) (H r)) := by
  rw [←H.image_connectedComponentIn hl,←H.image_connectedComponentIn hr,
    ←H.image_frontier,←H.image_frontier,←image_inter H.injective]
  exact image_mono hP

end MCWDClassification
