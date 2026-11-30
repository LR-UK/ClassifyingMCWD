module
public import MCWDClassification.TwoSegmentGermMetricCharts
public import MCWDClassification.SegmentInteriorMetricCharts
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology NNReal
namespace MCWDClassification
/-- At EVERY genuine interior point of the SAME original polygonal cut,
including its finite corners, derive a GLOBAL metric chart with BOTH
Lipschitz bounds and exact local carrier-axis equality. -/
theorem polygonal_complex_arc_interior_bilipschitz_im_axis
    {A : Set ℂ} {p q z : ℂ}
    (hp : IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A))
    (ha : IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A)
      (EremenkosConjecture.complexPlaneHomeomorph p) (EremenkosConjecture.complexPlaneHomeomorph q))
    (hz : z ∈ A \ {p,q}) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e z = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ z ∈ V ∧
      ∀ w ∈ V,w ∈ A ↔ (e w).im = 0 := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨m,B,hB,h0,h1⟩ := exists_preArc_of_isArcBetween ha hp
  have hzB : H z ∈ B.carrier := hB.symm ▸ mem_image_of_mem H hz.1
  have hzends : z ∉ ({H.symm (B.vertex 0),H.symm (B.vertex (m+1))} : Set ℂ) := by
    have h0' : B.vertex 0 = H p := h0
    have h1' : B.vertex (m+1) = H q := h1
    simpa only [h0',h1',H.symm_apply_apply] using hz.2
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  by_cases hzQ : z ∈ Q
  · obtain ⟨i,hi,hzi⟩ := (preArc_complex_finite_vertex_markers B).2.2 z hzQ hzends
    obtain ⟨hL,hR,hmeet⟩ := preArc_interior_vertex_segment_geometry B i hi
    have hg : ∀ᶠ w in 𝓝 (LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv (B.vertex (i+1))),
        w ∈ A ↔ H w ∈ segment ℝ (B.vertex (i+1)) (B.vertex i) ∪ segment ℝ (B.vertex (i+1)) (B.vertex (i+2)) := by
      filter_upwards [preArc_complex_interior_vertex_germ B i hi] with w hw
      rw [←H.injective.mem_set_image,hB.symm]
      exact hw
    obtain ⟨K,K',e,V,he0,hLip,hLipi,hVo,hpV,hea⟩ := native_two_segment_germ_bilipschitz_im_axis
      (B.vertex (i+1)) (B.vertex i) (B.vertex (i+2)) hL hR hmeet hg
    have hpoint : LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv (B.vertex (i+1)) = z := by
      rw [hzi]
      have hh := polygon_planeComplexEquiv_complexPlaneHomeomorph (H.symm (B.vertex (i+1)))
      change LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv
        (H (H.symm (B.vertex (i+1)))) = H.symm (B.vertex (i+1)) at hh
      rwa [H.apply_symm_apply] at hh
    exact ⟨K,K',e,V,hpoint ▸ he0,hLip,hLipi,hVo,hpoint ▸ hpV,hea⟩
  · have hpv : H z ∉ B.vertex '' Iic (m+1) := by
      rintro ⟨i,hi,hiz⟩
      exact hzQ ⟨B.vertex i,⟨i,hi,rfl⟩,by rw [hiz,H.symm_apply_apply]⟩
    obtain ⟨i,_hi,hzedge,hgEdge⟩ := preArc_nonvertex_locally_one_edge B hzB hpv
    obtain ⟨K,K',e,V,he0,hLip,hLipi,hVo,hzV,hea⟩ := plane_segment_interior_bilipschitz_im_axis (B.vertex_ne (i := i)) hzedge
    have hg : ∀ᶠ w in 𝓝 z,w ∈ A ↔ w ∈ H ⁻¹' segment ℝ (B.vertex i) (B.vertex (i+1)) := by
      filter_upwards [H.continuous.continuousAt.eventually hgEdge] with w hw
      rw [←H.injective.mem_set_image,hB.symm]
      exact hw
    obtain ⟨O,hO,hOo,hzO⟩ := _root_.mem_nhds_iff.mp hg
    refine ⟨K,K',e,V ∩ O,he0,hLip,hLipi,hVo.inter hOo,⟨hzV,hzO⟩,?_⟩
    intro w hw
    have hh : w ∈ A ↔ w ∈ H ⁻¹' segment ℝ (B.vertex i) (B.vertex (i+1)) := hO hw.2
    exact hh.trans (hea w hw.1)
end MCWDClassification
