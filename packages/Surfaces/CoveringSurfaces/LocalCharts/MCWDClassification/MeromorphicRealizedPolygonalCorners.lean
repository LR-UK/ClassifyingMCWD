module
public import MCWDClassification.PolygonalArcComplexCornerGerms
public import MCWDClassification.MeromorphicInteriorCornerAxisCharts

@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME realized polygonal target carrier supplies its own interior
corner geometry; actual critical avoidance derives FULL real-line source
charts and two-sided plaques. No target germ or source atlas is assumed,
and genuine interior vertices never become half-line endpoints. -/
theorem forwardComponent_realized_polygonal_interior_vertex_real_chart
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) (R : ℝ) (A : Set ℂ)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    {m : ℕ} (B : PreArc m)
    (htarget : EremenkosConjecture.complexPlaneHomeomorph '' A = B.carrier)
    (i : ℕ) (hi : i < m) {p : ℂ}
    (hp : p ∈ connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a)
    (hfp : f.representative p = planeComplexEquiv (B.vertex (i+1))) :
    let C := connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
    let K := closure C ∩ f.representative ⁻¹' A
    p ∈ K ∧ (∃ e : OpenPartialHomeomorph K ℝ,∀ h : p ∈ K,(⟨p,h⟩ : K) ∈ e.source) ∧
      Nonempty (MCWDClassification.TwoSidedCurvePlaque K p) := by
  let E := EremenkosConjecture.complexPlaneHomeomorph
  have he : E (planeComplexEquiv (B.vertex (i+1))) = B.vertex (i+1) := by
    apply planeComplexEquiv.injective
    exact MCWDClassification.polygon_planeComplexEquiv_complexPlaneHomeomorph _
  have hpB : E (f.representative p) ∈ B.carrier := by
    rw [hfp,he]
    exact B.edge_subset_carrier (i := i) (by omega) (right_mem_segment ℝ _ _)
  have hpA : f.representative p ∈ A := by
    obtain ⟨y,hy,hey⟩ := htarget.symm ▸ hpB
    exact E.injective hey ▸ hy
  have hpre : E ⁻¹' B.carrier = A := by rw [←htarget,preimage_image_eq _ E.injective]
  obtain ⟨hL,hR,hmeet⟩ := MCWDClassification.preArc_interior_vertex_segment_geometry B i hi
  have hgerm : ∀ᶠ y in 𝓝 (planeComplexEquiv (B.vertex (i+1))),y ∈ A ↔
      E y ∈ segment ℝ (B.vertex (i+1)) (B.vertex i) ∪
        segment ℝ (B.vertex (i+1)) (B.vertex (i+2)) := by
    have hg := MCWDClassification.preArc_complex_interior_vertex_germ B i hi
    change ∀ᶠ y in 𝓝 (planeComplexEquiv (B.vertex (i+1))),y ∈ E ⁻¹' B.carrier ↔ _ at hg
    rwa [hpre] at hg
  exact f.forwardComponent_interior_two_segment_corner_real_chart_and_plaque
    hz n hΩ a R A havoid hp hpA (B.vertex (i+1)) (B.vertex i) (B.vertex (i+2))
    hfp hL hR hmeet hgerm

end WanderingDynamics.PlaneMeromorphicMap
