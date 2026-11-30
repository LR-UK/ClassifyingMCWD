module
public import MCWDClassification.PolygonalPreimageArcCharts
public import MCWDClassification.AnalyticArcCriticalRadii
public import MCWDClassification.MeromorphicRadialCutExhaustion

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual full compact-target preimage frontier is the actual target
frontier preimage inside the source. This uses the previously proved finite
closure identity and openness, without global properness. -/
theorem forwardComponent_compact_target_preimage_frontier
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) :
    frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) =
      (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' frontier Ω := by
  have hW := f.forwardComponent_target_preimage_isOpen hz n hΩ
  rw [hW.frontier_eq, f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV,
    hΩ.frontier_eq]
  ext w
  simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage]
  tauto

/-- The actual polygonal Fatou-preimage frontier has a CONSTRUCTED finite
corner set and null critical-radius set. Every good-circle intersection
away from corner preimages has an actual analytic chart with nonzero
radial derivative; no countable atlas/transversality premise is added. -/
theorem forwardComponent_polygonal_frontier_null_critical_radii
    (f : PlaneMeromorphicMap) (z : ℂ) (n : ℕ) (Ω : Set ℂ)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    ∃ P : Set ℂ, P.Finite ∧
      let S := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P)
    ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ r : ℝ, r ∉ N → ∀ p ∈ S, ‖p‖ = r →
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
        AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
        DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  obtain ⟨P, hP, harcs⟩ := f.forwardComponent_polygonal_frontier_preimage_regular_arcs
    z n Ω s hJ hdis hfront hcircle havoid
  exact ⟨P, hP, MCWDClassification.exists_null_critical_radii_of_regular_analytic_arcs harcs⟩

end WanderingDynamics.PlaneMeromorphicMap
