module
public import MCWDClassification.PolygonalArcComplexVertexData
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification

/-- Every actual interior point of the SAME realized polygonal arc has
an ambient full-axis chart. Nonvertex points reuse analytic edge charts;
interior vertices reuse the derived two-segment real chart. No chart or
analyticity at a genuine corner is assumed. -/
theorem preArc_complex_axis_away_endpoints {m : ℕ} (B : PreArc m) {z : ℂ}
    (hz : EremenkosConjecture.complexPlaneHomeomorph z ∈ B.carrier)
    (hzEnds : z ∉ ({EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0),
      EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1))} : Set ℂ)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
      ∀ w ∈ e.source,EremenkosConjecture.complexPlaneHomeomorph w ∈ B.carrier ↔ (e w).re = 0 := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  obtain ⟨_,_,hinternal⟩ := preArc_complex_finite_vertex_markers B
  by_cases hzQ : z ∈ Q
  · obtain ⟨i,hi,hzi⟩ := hinternal z hzQ hzEnds
    have heq : H.symm (B.vertex (i+1)) = planeComplexEquiv (B.vertex (i+1)) := by
      have hh := polygon_planeComplexEquiv_complexPlaneHomeomorph (H.symm (B.vertex (i+1)))
      change planeComplexEquiv (H (H.symm (B.vertex (i+1)))) = H.symm (B.vertex (i+1)) at hh
      rw [H.apply_symm_apply] at hh
      exact hh.symm
    have hzv : z = planeComplexEquiv (B.vertex (i+1)) := hzi.trans heq
    rw [hzv]
    exact preArc_complex_interior_vertex_axis_coordinate B i hi
  · obtain ⟨e,hze,_,_,he0,heaxis⟩ := preArc_complex_nonvertex_regular_analytic B hz hzQ
    exact ⟨e,hze,he0,heaxis⟩

end MCWDClassification
