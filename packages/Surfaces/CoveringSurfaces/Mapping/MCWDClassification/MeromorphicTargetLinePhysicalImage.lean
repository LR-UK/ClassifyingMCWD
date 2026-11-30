module
public import MCWDClassification.CompactPhysicalAnalyticImage
public import MCWDClassification.MeromorphicTargetLineCurveCover
public import MCWDClassification.RadialCutAnalyticFrontiers

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- For the SAME actual noncritical radial cut, derive finite source corner
and target overlay exceptions, and genuine regular analytic germs of the WHOLE
physical target image. No target edge, graph or image-germ equality is assumed.
Circle/frontier finiteness and noncriticality are outputs of the existing good
radius selectors; neither properness of the full map nor a target partition is used. -/
theorem forwardComponent_radial_cut_physical_image_regular_off_finite_of_target_lines
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (L : Finset (Set ℂ)) (hcover : frontier Ω ⊆ ⋃ B ∈ L,B)
    (hL : ∀ B ∈ L,IsClosed B ∧ ∀ p ∈ B,FunctionTheory.HasRegularAnalyticArcAt B p)
    (P : Set ℂ) (hP : P.Finite)
    (harcs : ∀ p ∈ (f.forwardComponent z n : Set ℂ) ∩
        f.representative ⁻¹' (frontier Ω \ P),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P)) p)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ), ‖p‖ = R → deriv f.representative p ≠ 0)
    (hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
      sphere (0 : ℂ) R).Finite) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let K := frontier C
    ∃ T E : Set ℂ, T.Finite ∧ E.Finite ∧ f.representative '' T ⊆ E ∧
      (∀ p ∈ K, p ∉ T → FunctionTheory.HasRegularAnalyticArcAt K p) ∧
      (∀ y ∈ f.representative '' K, y ∉ E →
        FunctionTheory.HasRegularAnalyticArcAt (f.representative '' K) y) ∧
      ∀ y ∈ (f.representative '' K) ∩ Ω, y ∉ E →
        FunctionTheory.HasRegularAnalyticArcAt ((f.representative '' K) ∩ Ω) y := by
  obtain ⟨T, hT, hactual⟩ := f.forwardComponent_radial_cut_frontier_analytic_off_finite
    hn hz n Ω hΩ hΩk hΩV a hR P hP harcs hfinite
  obtain ⟨L, hL, hK, hf, hd, hcover, hcompact, hregular⟩ :=
    f.forwardComponent_radial_cut_extending_curve_cover_of_target_lines hn hz n hΩ hΩk hΩV
      L hcover hL havoid a hR hcritical
  obtain ⟨E, hE, hTE, _, himage⟩ := MCWDClassification.compact_analytic_image_regular_off_finite
    hK hf hd _ hcover hcompact hregular T hT hactual
  refine ⟨T, E, hT, hE, hTE, hactual, himage, ?_⟩
  intro y hy hyE
  have hh := MCWDClassification.hasRegularAnalyticArcAt_inter_open
    (himage y hy.1 hyE) hΩ hy.2
  simpa only [inter_comm Ω] using hh

end WanderingDynamics.PlaneMeromorphicMap
