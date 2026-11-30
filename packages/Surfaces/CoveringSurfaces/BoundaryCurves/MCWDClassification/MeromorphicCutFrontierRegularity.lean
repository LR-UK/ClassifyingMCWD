module
public import MCWDClassification.MeromorphicFiniteTransverseCuts
public import MCWDClassification.RadialCutAnalyticFrontiers

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The selected ACTUAL cut frontiers are analytic away from constructed
finite exceptional sets, with finite transverse circle intersections and
the original cofinal length-area limit. These are local regularity outputs;
finite arc subdivision, corner valence and Jordan decomposition are still
separate obligations, not inferred from finite exceptions alone. -/
theorem forwardComponent_regular_transverse_cut_frontiers
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) {a : ℂ}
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
    let δ := NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (W ∩ ball (0 : ℂ) r) a) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) r) a, δ w ^ 2
    ∃ P : Set ℂ, P.Finite ∧
    let S := U ∩ f.representative ⁻¹' (frontier Ω \ P)
    (∀ p ∈ S, FunctionTheory.HasRegularAnalyticArcAt S p) ∧
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) ∧
      (∀ k : ℕ, (frontier W ∩ sphere (0 : ℂ) (r k)).Finite) ∧
      (∀ k : ℕ, ∃ T : Set ℂ, T.Finite ∧
        ∀ p ∈ frontier (connectedComponentIn (W ∩ ball (0 : ℂ) (r k)) a), p ∉ T →
          FunctionTheory.HasRegularAnalyticArcAt
            (frontier (connectedComponentIn (W ∩ ball (0 : ℂ) (r k)) a)) p) ∧
      ∀ k : ℕ, ∀ p ∈ frontier W ∩ sphere (0 : ℂ) (r k),
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
        AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
        DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  obtain ⟨P, hP, harcs, r, hr, htop, hlim, hfinite, hdata⟩ :=
    f.forwardComponent_polygonal_regular_transverse_cuts hn hz n hΩ hΩk hΩV ha
      s hJ hdis hfront hcircle havoid N hN
  refine ⟨P, hP, harcs, r, hr, htop, hlim, hfinite, ?_, hdata⟩
  intro k
  exact f.forwardComponent_radial_cut_frontier_analytic_off_finite hn hz n Ω hΩ hΩk hΩV a
    (hr k).1 P hP harcs (hfinite k)

end WanderingDynamics.PlaneMeromorphicMap
