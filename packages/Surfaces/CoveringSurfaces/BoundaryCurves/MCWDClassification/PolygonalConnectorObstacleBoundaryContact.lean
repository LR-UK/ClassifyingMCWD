module
public import MCWDClassification.PolygonalConnectorBoundaryContact
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Original-boundary bank contact survives an arbitrary CLOSED old cut
obstacle disjoint from that boundary. All local data still come from the
SAME original polygon and connector; the total cut germ equals the new
connector germ near the hub. No Jordan-frontier claim for the slit domain. -/
theorem polygonal_connector_endpoint_contact_with_closed_obstacle
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hCJ : EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier ∈ s)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0})
    (O : Set ℂ) (hO : IsClosed O)
    (hOC : Disjoint O (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier)) (x : ℂ) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    let C := H ⁻¹' J.carrier
    let P := O ∪ H ⁻¹' B.carrier
    let p := H.symm (B.vertex 0)
    p ∈ closure (connectedComponentIn (Ω \ P) x) →
      ((C \ {p}) ∩ frontier (connectedComponentIn (Ω \ P) x)).Nonempty := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let C := H ⁻¹' J.carrier
  let A := H ⁻¹' B.carrier
  let P := O ∪ A
  let p := H.symm (B.vertex 0)
  change p ∈ closure (connectedComponentIn (Ω \ P) x) →
    ((C \ {p}) ∩ frontier (connectedComponentIn (Ω \ P) x)).Nonempty
  intro hpx
  obtain ⟨a,b,c,hpa,hpb,hpc,hab,hac,hbc,hsa,hsb,hsc,hCg,hAg⟩ :=
    polygonal_connector_complex_three_segment_germs J B hp hmeet
  obtain ⟨δ,hδc,_,hδimage,_,_⟩ := preArc_complex_unit_embedding B
  have hδA : δ '' Icc 0 1 = A := hδimage
  have hAc : IsClosed A := (show IsCompact A from hδA ▸ isCompact_Icc.image_of_continuousOn hδc).isClosed
  have hPc : IsClosed P := hO.union hAc
  have hpC : p ∈ C := by
    change H (H.symm (B.vertex 0)) ∈ J.carrier
    simpa only [H.apply_symm_apply] using hp
  have hpO : p ∉ O := fun h => disjoint_left.mp hOC h hpC
  have hPg : ∀ᶠ z in 𝓝 p,z ∈ P ↔ z ∈ segment ℝ p c := by
    filter_upwards [hAg,hO.isOpen_compl.mem_nhds hpO] with z hz hzO
    change (z ∈ O ∨ z ∈ A) ↔ z ∈ segment ℝ p c
    exact (or_iff_right hzO).trans hz
  have hCF : C ⊆ frontier Ω := by
    intro z hz
    exact hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hCJ,hz⟩
  have hFg : ∀ᶠ z in 𝓝 p,z ∈ frontier Ω ↔ z ∈ C := by
    have hg := finite_disjoint_closed_family_locally_eq_member s
      (fun D hD => (hJ D hD).isCompact.isClosed) hdis hCJ hpC
    filter_upwards [hg] with z hz
    rw [hfront]
    exact hz
  exact three_segment_endpoint_component_boundary_contact hΩ hPc p a b c hpa hpb hpc hab hac hbc
    hsa hsb (fun z hz => Or.inr (hsc hz)) hCF hCg hPg hFg x hpx

end MCWDClassification
