module
public import MCWDClassification.MeromorphicAnalyticCellRadialJordanFrontiers
public import MCWDClassification.MeromorphicPolygonalCriticalRadii
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Actual ORIGINAL polygonal targets supply one null exceptional-radius
set for ALL marked radial components. Corner exclusions, analytic Sard
data, every source-frontier chart and finite disjoint Jordan family are
DERIVED; no radial source chart or Jordan certificate is an input. This
uses polygonality only for the original target, not its cut cells. -/
theorem forwardComponent_polygonal_target_good_radii_jordan_frontiers
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B)
    (hPoly : ∀ B ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    ∃ M : Set ℝ,volume M = 0 ∧ (0 : ℝ) ∈ M ∧
      ∀ R : ℝ,0 < R → R ∉ M → ∀ a : ℂ,
        let D := connectedComponentIn
          (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
        IsCompact (frontier D) ∧
          (∀ v ∈ frontier D,∃ e : OpenPartialHomeomorph ℂ ℂ,v ∈ e.source ∧ e v = 0 ∧
            ∀ w ∈ e.source,w ∈ frontier D ↔ (e w).re = 0) ∧
          (∀ v : frontier D,∃ e : OpenPartialHomeomorph (frontier D) ℝ,v ∈ e.source) ∧
          ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier D ∧
            (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ b,∀ D' ∈ b,C ≠ D' → Disjoint C D') := by
  obtain ⟨P,hP,N,hN,h0,hSard⟩ := f.forwardComponent_polygonal_frontier_null_critical_radii
    z n Ω s hJ hdis hfront hPoly havoid
  exact f.forwardComponent_analytic_cell_good_radii_jordan_frontiers hn hz n hΩ hΩc hΩk hΩV
    s hJ hdis hfront havoid P hP N hN h0 hSard
end WanderingDynamics.PlaneMeromorphicMap
