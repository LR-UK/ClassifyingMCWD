module
public import MCWDClassification.PolygonalConnectorBoundaryContact
public import MCWDClassification.BoundaryArcComponentPropagation
public import MCWDClassification.CutBoundaryComponentUniqueness
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- ACTUAL components approaching the original polygonal connector's
endpoint on a boundary member met ONLY there must coincide. Actual local
bank contact, propagation along the connected punctured Jordan boundary,
and occupied-side uniqueness are all derived by checked geometric APIs.
No nonseparation/connected-cut conclusion is inserted as an input. -/
theorem polygonal_connector_endpoint_components_equal
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hCJ : EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier ∈ s)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0}) (x y : ℂ) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    let P := H ⁻¹' B.carrier
    let p := H.symm (B.vertex 0)
    p ∈ closure (connectedComponentIn (Ω \ P) x) →
      p ∈ closure (connectedComponentIn (Ω \ P) y) →
      connectedComponentIn (Ω \ P) x = connectedComponentIn (Ω \ P) y := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let C := H ⁻¹' J.carrier
  let P := H ⁻¹' B.carrier
  let p := H.symm (B.vertex 0)
  change p ∈ closure (connectedComponentIn (Ω \ P) x) →
    p ∈ closure (connectedComponentIn (Ω \ P) y) →
    connectedComponentIn (Ω \ P) x = connectedComponentIn (Ω \ P) y
  intro hpx hpy
  have hmx := polygonal_connector_endpoint_component_boundary_contact hΩ s hJ hdis hfront
    J B hCJ hp hmeet x hpx
  have hmy := polygonal_connector_endpoint_component_boundary_contact hΩ s hJ hdis hfront
    J B hCJ hp hmeet y hpy
  obtain ⟨δ,hδc,_,hδimage,_,_⟩ := preArc_complex_unit_embedding B
  have hδP : δ '' Icc 0 1 = P := hδimage
  have hPc : IsClosed P := by
    have hk : IsCompact P := hδP ▸ isCompact_Icc.image_of_continuousOn hδc
    exact hk.isClosed
  have hCP : C ∩ P ⊆ {p} := by
    intro z hz
    have hh : H z ∈ ({B.vertex 0} : Set Schoenflies.Plane) := hmeet ▸ hz
    have heq : H z = B.vertex 0 := mem_singleton_iff.mp hh
    exact mem_singleton_iff.mpr (H.injective (heq.trans (H.apply_symm_apply (B.vertex 0)).symm))
  have hpropY := jordan_boundary_minus_cut_endpoint_component_frontier
    hΩ hPc s hJ hdis hfront hCJ p hCP y hmy
  obtain ⟨a,ha,haX⟩ := hmx
  have haY : a ∈ frontier (connectedComponentIn (Ω \ P) y) := hpropY ha
  have haF : a ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hCJ,ha.1⟩
  have haP : a ∉ P := fun haP => ha.2 (hCP ⟨ha.1,haP⟩)
  exact cut_components_eq_of_common_frontier_off_closed_cut hΩ hΩc hPc s hJ hdis hfront haF haP x y haX haY

end MCWDClassification
