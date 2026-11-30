module
public import MCWDClassification.MeromorphicCompleteCutFrontierCharts
public import MCWDClassification.MeromorphicCutFrontierRegularity

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME actual cofinal length-area cuts now have compact, everywhere
real-charted frontiers, analytic away from constructed finite exceptions.
This is the actual input for the finite endpoint-only arc subdivision; no
finite arcs, valence or Jordan conclusion is silently assumed. -/
theorem forwardComponent_charted_length_area_cuts
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := fun r => connectedComponentIn (W ∩ ball (0 : ℂ) r) a
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral ((frontier (C r) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in C r, δ w ^ 2
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) ∧
      ∀ k, IsCompact (frontier (C (r k))) ∧
        (∀ p : frontier (C (r k)),
          ∃ e : OpenPartialHomeomorph (frontier (C (r k))) ℝ, p ∈ e.source) ∧
        ∃ T : Set ℂ, T.Finite ∧ ∀ p ∈ frontier (C (r k)), p ∉ T →
          FunctionTheory.HasRegularAnalyticArcAt (frontier (C (r k))) p := by
  obtain ⟨P,hP,_,r,hr,htop,hlim,_,hfinite,hdata⟩ :=
    f.forwardComponent_regular_transverse_cut_frontiers hn hz n hΩ hΩk hΩV ha
      s hJ hdis hfront hcircle havoid N hN
  refine ⟨r,hr,htop,hlim,?_⟩
  intro k
  obtain ⟨hcompact,_,hcharts⟩ := f.forwardComponent_radial_cut_frontier_complete_charts
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront havoid P hP a (r k) (hr k).1 (hdata k)
  exact ⟨hcompact,hcharts,hfinite k⟩

end WanderingDynamics.PlaneMeromorphicMap
