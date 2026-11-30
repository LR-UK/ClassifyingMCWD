module
public import MCWDClassification.PolygonalConnectorObstacleBoundaryContact
public import MCWDClassification.BoundaryArcComponentPropagation
public import MCWDClassification.CutBoundaryComponentUniqueness
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Previous CLOSED cuts disjoint from the next untouched original boundary
are retained literally. Any two actual components approaching the new
connector's endpoint coincide, with all bank contact/topology derived.
No boundary classification of a slit domain is assumed. -/
theorem polygonal_connector_obstacle_endpoint_components_equal
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hCJ : EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier ∈ s)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0})
    (O : Set ℂ) (hO : IsClosed O)
    (hOC : Disjoint O (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier)) (x y : ℂ) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    let P := O ∪ H ⁻¹' B.carrier
    let p := H.symm (B.vertex 0)
    p ∈ closure (connectedComponentIn (Ω \ P) x) →
      p ∈ closure (connectedComponentIn (Ω \ P) y) →
      connectedComponentIn (Ω \ P) x = connectedComponentIn (Ω \ P) y := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let C := H ⁻¹' J.carrier
  let A := H ⁻¹' B.carrier
  let P := O ∪ A
  let p := H.symm (B.vertex 0)
  change p ∈ closure (connectedComponentIn (Ω \ P) x) →
    p ∈ closure (connectedComponentIn (Ω \ P) y) →
    connectedComponentIn (Ω \ P) x = connectedComponentIn (Ω \ P) y
  intro hpx hpy
  have hmx := polygonal_connector_endpoint_contact_with_closed_obstacle hΩ s hJ hdis hfront
    J B hCJ hp hmeet O hO hOC x hpx
  have hmy := polygonal_connector_endpoint_contact_with_closed_obstacle hΩ s hJ hdis hfront
    J B hCJ hp hmeet O hO hOC y hpy
  obtain ⟨δ,hδc,_,hδimage,_,_⟩ := preArc_complex_unit_embedding B
  have hδA : δ '' Icc 0 1 = A := hδimage
  have hAc : IsClosed A := (show IsCompact A from hδA ▸ isCompact_Icc.image_of_continuousOn hδc).isClosed
  have hPc : IsClosed P := hO.union hAc
  have hCP : C ∩ P ⊆ {p} := by
    intro z hz
    rcases hz.2 with hzO | hzA
    · exact False.elim (disjoint_left.mp hOC hzO hz.1)
    · have hh : H z ∈ ({B.vertex 0} : Set Schoenflies.Plane) := hmeet ▸ ⟨hz.1,hzA⟩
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
