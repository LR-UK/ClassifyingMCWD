module
public import MCWDClassification.MeromorphicPolygonalEndpointCharts
public import MCWDClassification.HalfLineChartsFromAmbientAxis

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME actual polygonal lifted carrier has FULL real-line ambient
charts/plaques at all interior points (including genuine corners) and
centred NNReal charts ONLY at true endpoints. No atlas/finite-arc conclusion
is an input. Both finite marker roles P/Q remain explicitly separate. -/
theorem forwardComponent_polygonal_arc_real_halfline_charts
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ D ∈ s,TauCeti.IsJordanCurve D)
    (hdis : ∀ D ∈ s,∀ D' ∈ s,D ≠ D' → Disjoint D D')
    (hfront : frontier Ω = ⋃ D ∈ s,D) (a : ℂ)
    (A : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω)
    {m : ℕ} (B : PreArc m)
    (htarget : EremenkosConjecture.complexPlaneHomeomorph '' A = B.carrier)
    (hinterior : A \ {EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0),
      EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1))} ⊆ Ω)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hends : EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0) ∈ frontier Ω ∧
      EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1)) ∈ frontier Ω) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    let P := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
    let Q := H.symm '' (B.vertex '' Iic (m+1))
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ R,0 < R → R ∉ N →
        let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
        let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
        let K := closure C ∩ f.representative ⁻¹' A
        let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
        IsCompact K ∧ E.Finite ∧ E ⊆ K ∧
        (∀ p ∈ K,p ∉ E → p ∈ C) ∧
        (∀ p ∈ K,p ∉ E → f.representative p ∉ Q → FunctionTheory.HasRegularAnalyticArcAt K p) ∧
        (∀ p ∈ K,p ∉ E → ∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
          ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0) ∧
        (∀ p ∈ K,p ∉ E → Nonempty (MCWDClassification.TwoSidedCurvePlaque K p)) ∧
        (∀ p : K,(p : ℂ) ∉ E → ∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∧
        (∀ p : K,(p : ℂ) ∈ E → ∃ q : OpenPartialHomeomorph K NNReal,p ∈ q.source ∧ q p = 0) ∧
        ∀ p : K,(∃ q : OpenPartialHomeomorph K ℝ,p ∈ q.source) ∨
          (∃ q : OpenPartialHomeomorph K NNReal,p ∈ q.source ∧ q p = 0) := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P : Set ℂ := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  obtain ⟨N,hN,hzero,hgeometry⟩ := f.forwardComponent_polygonal_arc_all_endpoint_charts
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront a A hA hAΩ B htarget hinterior havoid hends
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  obtain ⟨hK,hEf,hEK,hinside,hregular,haxis,hplaque,hreal,hend⟩ := hgeometry R hR hRN
  have hhalf : ∀ p : K,(p : ℂ) ∈ E → ∃ q : OpenPartialHomeomorph K NNReal,p ∈ q.source ∧ q p = 0 := by
    intro p hp
    obtain ⟨q,hpq,hq0,hqa⟩ := hend p hp
    exact MCWDClassification.halfline_chart_on_subtype_of_half_axis_coordinate q K p hpq hq0 hqa
  refine ⟨hK,hEf,hEK,hinside,hregular,haxis,hplaque,hreal,hhalf,?_⟩
  intro p
  by_cases hp : (p : ℂ) ∈ E
  · exact Or.inr (hhalf p hp)
  · exact Or.inl (hreal p hp)

end WanderingDynamics.PlaneMeromorphicMap
