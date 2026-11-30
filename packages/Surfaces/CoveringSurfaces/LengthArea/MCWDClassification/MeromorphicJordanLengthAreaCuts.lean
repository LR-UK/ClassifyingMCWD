module
public import MCWDClassification.MeromorphicChartedLengthAreaCuts
public import MCWDClassification.ComplexCompactRealChartJordanFamily

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Bolsch's actual cofinal length-area cuts have frontiers equal to finite
pairwise disjoint families of Jordan curves. These are the ORIGINAL actual
frontiers, obtained through actual curved arcs and degree-two drawings;
there is no polygonal replacement of the source boundary or Jordan premise.
The same r, length, area and finite analytic exceptions are retained. -/
theorem forwardComponent_jordan_length_area_cuts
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
        ∃ J : Finset (Set ℂ), (⋃ B ∈ J, B) = frontier (C (r k)) ∧
          (∀ B ∈ J, TauCeti.IsJordanCurve B) ∧
          (∀ B ∈ J, ∀ D ∈ J, B ≠ D → Disjoint B D) ∧
          ∃ T : Set ℂ, T.Finite ∧ ∀ p ∈ frontier (C (r k)), p ∉ T →
            FunctionTheory.HasRegularAnalyticArcAt (frontier (C (r k))) p := by
  obtain ⟨r,hr,htop,hlim,hregular⟩ :=
    f.forwardComponent_charted_length_area_cuts hn hz n hΩ hΩc hΩk hΩV ha
      s hJ hdis hfront hcircle havoid N hN
  refine ⟨r,hr,htop,hlim,?_⟩
  intro k
  obtain ⟨hcompact,hcharts,hfinite⟩ := hregular k
  obtain ⟨J,hcover,hJordan,hpairwise⟩ :=
    MCWDClassification.exists_complex_disjoint_jordan_family_of_compact_real_charts
      _ hcompact hcharts
  exact ⟨hcompact,J,hcover,hJordan,hpairwise,hfinite⟩

end WanderingDynamics.PlaneMeromorphicMap
