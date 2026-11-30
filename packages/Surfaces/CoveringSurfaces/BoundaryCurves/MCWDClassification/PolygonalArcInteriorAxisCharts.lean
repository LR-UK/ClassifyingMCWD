module
public import MCWDClassification.PolygonalArcComplexVertexData
public import MCWDClassification.PolygonalNetworkPreArcPresentation
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
namespace MCWDClassification
/-- Every genuine interior point of the ORIGINAL polygonal arc, including
all its finite corners, has an actual full-axis chart. True endpoints alone
are excluded. No smoothness assumption at a polygon corner is made. -/
theorem polygonal_complex_arc_interior_axis_chart
    {A : Set ℂ} {p q z : ℂ}
    (hp : IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A))
    (ha : IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A)
      (EremenkosConjecture.complexPlaneHomeomorph p) (EremenkosConjecture.complexPlaneHomeomorph q))
    (hz : z ∈ A \ {p,q}) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
      ∀ w ∈ e.source,w ∈ A ↔ (e w).re = 0 := by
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
    have hpeq : H.symm (B.vertex (i+1)) = LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv (B.vertex (i+1)) := by
      have hh := polygon_planeComplexEquiv_complexPlaneHomeomorph (H.symm (B.vertex (i+1)))
      change LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv
        (H (H.symm (B.vertex (i+1)))) = H.symm (B.vertex (i+1)) at hh
      rw [H.apply_symm_apply] at hh
      exact hh.symm
    have hzEq : z = LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv (B.vertex (i+1)) := hzi.trans hpeq
    obtain ⟨e,hze,he0,hea⟩ := preArc_complex_interior_vertex_axis_coordinate B i hi
    refine ⟨e,?_,?_,?_⟩
    · simpa only [hzEq] using hze
    · simpa only [hzEq] using he0
    · intro w hw
      rw [←H.injective.mem_set_image,hB.symm]
      exact hea w hw
  · obtain ⟨e,hze,_holo,_hinv,he0,hea⟩ := preArc_complex_nonvertex_regular_analytic B hzB hzQ
    refine ⟨e,hze,he0,?_⟩
    intro w hw
    rw [←H.injective.mem_set_image,hB.symm]
    exact hea w hw
end MCWDClassification
