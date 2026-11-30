module
public import MCWDClassification.PolygonalArcInteriorVertexGerms

@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification

/-- Original fixed complex coordinates transport the DERIVED PreArc corner
germ exactly; the target vertex list is the existing same-carrier witness. -/
theorem preArc_complex_interior_vertex_germ {n : ℕ} (A : PreArc n)
    (i : ℕ) (hi : i < n) :
    ∀ᶠ z in 𝓝 (planeComplexEquiv (A.vertex (i+1))),
      EremenkosConjecture.complexPlaneHomeomorph z ∈ A.carrier ↔
      EremenkosConjecture.complexPlaneHomeomorph z ∈
        segment ℝ (A.vertex (i+1)) (A.vertex i) ∪
          segment ℝ (A.vertex (i+1)) (A.vertex (i+2)) := by
  let E := EremenkosConjecture.complexPlaneHomeomorph
  have he : E (planeComplexEquiv (A.vertex (i+1))) = A.vertex (i+1) := by
    apply planeComplexEquiv.injective
    exact polygon_planeComplexEquiv_complexPlaneHomeomorph _
  have hc : Tendsto E (𝓝 (planeComplexEquiv (A.vertex (i+1)))) (𝓝 (A.vertex (i+1))) := by
    have hc0 : ContinuousAt E (planeComplexEquiv (A.vertex (i+1))) := E.continuous.continuousAt
    change Tendsto E (𝓝 (planeComplexEquiv (A.vertex (i+1)))) (𝓝 (E (planeComplexEquiv (A.vertex (i+1))))) at hc0
    rwa [he] at hc0
  exact hc.eventually (preArc_interior_vertex_two_segment_germ A i hi)

/-- DERIVE an actual ambient full-axis chart at every realized polygonal
INTERIOR vertex. No target corner-germ/axis premise is supplied. -/
theorem preArc_complex_interior_vertex_axis_coordinate {n : ℕ} (A : PreArc n)
    (i : ℕ) (hi : i < n) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,planeComplexEquiv (A.vertex (i+1)) ∈ e.source ∧
      e (planeComplexEquiv (A.vertex (i+1))) = 0 ∧
      ∀ z ∈ e.source,EremenkosConjecture.complexPlaneHomeomorph z ∈ A.carrier ↔ (e z).re = 0 := by
  obtain ⟨hL,hR,hmeet⟩ := preArc_interior_vertex_segment_geometry A i hi
  exact exists_two_segment_corner_axis_coordinate (A.vertex (i+1)) (A.vertex i) (A.vertex (i+2))
    hL hR hmeet (preArc_complex_interior_vertex_germ A i hi)

end MCWDClassification

