module
public import MCWDClassification.PolygonalUntouchedBoundaryNonseparation
public import MCWDClassification.JordanFrontierHomeomorph
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification

/-- Apply the proved genuine nonseparation induction step to the SAME
native Plane carriers used by the actual connector selector. The fixed
complex/plane homeomorphism transports sets exactly; no replacement graph,
slit classification or geometric conclusion is assumed. -/
theorem polygonal_untouched_boundary_crosscut_nonseparating_plane
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hCJ : J.carrier ∈ s) (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0})
    (hq : B.vertex (m+1) ∈ frontier Ω)
    (O : Set Plane) (hO : IsClosed O) (hOC : Disjoint O J.carrier)
    (hWc : IsConnected (Ω \ O))
    (hinside : B.carrier \ {B.vertex 0,B.vertex (m+1)} ⊆ Ω \ O) :
    IsConnected ((Ω \ O) \ B.carrier) := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨t,ht,hJt,hdt,hft⟩ := exists_finite_jordan_frontier_homeomorph H.symm Ω s hJ hdis hfront
  have hΩpre : IsOpen (H ⁻¹' Ω) := hΩ.preimage H.continuous
  have hΩcpre : IsConnected (H ⁻¹' Ω) := H.isConnected_preimage.mpr hΩc
  have hfrontpre : frontier (H ⁻¹' Ω) = ⋃ C ∈ t,C := by
    simpa only [H.image_symm] using hft
  have hJpre : H ⁻¹' J.carrier ∈ t := by
    rw [ht]
    exact Finset.mem_image.mpr ⟨J.carrier,hCJ,by rw [H.image_symm]⟩
  have hqpre : H.symm (B.vertex (m+1)) ∈ frontier (H ⁻¹' Ω) := by
    have hh : H.symm (B.vertex (m+1)) ∈ H ⁻¹' frontier Ω := by
      change H (H.symm (B.vertex (m+1))) ∈ frontier Ω
      simpa only [H.apply_symm_apply] using hq
    rwa [H.preimage_frontier] at hh
  have hWcpre : IsConnected ((H ⁻¹' Ω) \ (H ⁻¹' O)) := by
    have hh := H.isConnected_preimage.mpr hWc
    rwa [preimage_sdiff] at hh
  have hEnds : H ⁻¹' ({B.vertex 0,B.vertex (m+1)} : Set Plane) =
      {H.symm (B.vertex 0),H.symm (B.vertex (m+1))} := by
    rw [←H.image_symm,image_pair]
  have hinsidepre : (H ⁻¹' B.carrier) \
      {H.symm (B.vertex 0),H.symm (B.vertex (m+1))} ⊆ (H ⁻¹' Ω) \ (H ⁻¹' O) := by
    have hh := preimage_mono hinside (f := H)
    rwa [preimage_sdiff,hEnds,preimage_sdiff] at hh
  have hc := polygonal_untouched_boundary_crosscut_nonseparating hΩpre hΩcpre
    t hJt hdt hfrontpre J B hJpre hp hmeet hqpre (H ⁻¹' O)
    (hO.preimage H.continuous) (hOC.preimage H) hWcpre hinsidepre
  apply H.isConnected_preimage.mp
  simpa only [preimage_sdiff] using hc

end MCWDClassification

