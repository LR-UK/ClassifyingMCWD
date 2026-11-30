module
public import MCWDClassification.PolygonalConnectorComplexGerms
public import MCWDClassification.ThreeSegmentEndpointBoundaryContact
public import MCWDClassification.PreArcComplexUnitEmbedding
public import MCWDClassification.JordanCurveAxisCharts
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- ACTUAL endpoint boundary contact for the SAME original polygonal
connector in a finite-Jordan target. Polygon/PreArc data construct every
literal germ and common-radius branch; sectors and occupied sides then
supply contact. No source atlas, endpoint star, bank or contact premise. -/
theorem polygonal_connector_endpoint_component_boundary_contact
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hCJ : EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier ∈ s)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0}) (x : ℂ) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    let C := H ⁻¹' J.carrier
    let P := H ⁻¹' B.carrier
    let p := H.symm (B.vertex 0)
    p ∈ closure (connectedComponentIn (Ω \ P) x) →
      ((C \ {p}) ∩ frontier (connectedComponentIn (Ω \ P) x)).Nonempty := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let C := H ⁻¹' J.carrier
  let P := H ⁻¹' B.carrier
  let p := H.symm (B.vertex 0)
  change p ∈ closure (connectedComponentIn (Ω \ P) x) →
    ((C \ {p}) ∩ frontier (connectedComponentIn (Ω \ P) x)).Nonempty
  intro hpx
  obtain ⟨a,b,c,hpa,hpb,hpc,hab,hac,hbc,hsa,hsb,hsc,hCg,hPg⟩ :=
    polygonal_connector_complex_three_segment_germs J B hp hmeet
  obtain ⟨δ,hδc,_,hδimage,_,_⟩ := preArc_complex_unit_embedding B
  have hδP : δ '' Icc 0 1 = P := hδimage
  have hPk : IsCompact P := by
    rw [←hδP]
    exact isCompact_Icc.image_of_continuousOn hδc
  have hpC : p ∈ C := by
    change H p ∈ J.carrier
    simpa only [p,H.apply_symm_apply] using hp
  have hCF : C ⊆ frontier Ω := by
    intro z hz
    rw [hfront]
    exact mem_iUnion₂.mpr ⟨C,hCJ,hz⟩
  have hFg : ∀ᶠ z in 𝓝 p,z ∈ frontier Ω ↔ z ∈ C := by
    have hg := finite_disjoint_closed_family_locally_eq_member s
      (fun D hD => (hJ D hD).isCompact.isClosed) hdis hCJ hpC
    filter_upwards [hg] with z hz
    rw [hfront]
    exact hz
  exact three_segment_endpoint_component_boundary_contact hΩ hPk.isClosed p a b c
    hpa hpb hpc hab hac hbc hsa hsb hsc hCF hCg hPg hFg x hpx

end MCWDClassification
