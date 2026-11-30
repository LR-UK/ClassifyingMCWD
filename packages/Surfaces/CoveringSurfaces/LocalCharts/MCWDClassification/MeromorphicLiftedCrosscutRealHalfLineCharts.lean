module
public import MCWDClassification.MeromorphicAllCrosscutEndpointCharts
public import MCWDClassification.HalfLineChartsFromAmbientAxis

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME compact actual lifted-crosscut carrier has derived real-line
charts away from its finite endpoint set and centred NNReal charts at its
endpoints. The meromorphic hypotheses construct ALL charts; no chart atlas,
half-line chart or finite arc cover is a premise. -/
theorem forwardComponent_fixed_arc_real_halfline_charts
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B) (a : ℂ)
    (A P : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω) (hP : P.Finite)
    (hinterior : A \ P ⊆ Ω)
    (harcs : ∀ y ∈ A \ P,FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hPfront : A ∩ P ⊆ frontier Ω)
    (hstraight : ∀ y ∈ A ∩ P,∃ b : ℂ,y ≠ b ∧
      ∀ᶠ w in 𝓝 y,w ∈ A ↔ w ∈ segment ℝ y b) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ R,0 < R → R ∉ N →
        let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
        let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
        let K := closure C ∩ f.representative ⁻¹' A
        let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
        IsCompact K ∧ E.Finite ∧ E ⊆ K ∧
        (∀ p ∈ K,p ∉ E → p ∈ C ∧ FunctionTheory.HasRegularAnalyticArcAt K p) ∧
        (∀ p : K,(p : ℂ) ∉ E → ∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∧
        (∀ p : K,(p : ℂ) ∈ E → ∃ e : OpenPartialHomeomorph K NNReal,
          p ∈ e.source ∧ e p = 0) ∧
        ∀ p : K,(∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∨
          (∃ e : OpenPartialHomeomorph K NNReal,p ∈ e.source ∧ e p = 0) := by
  obtain ⟨N,hN,hzero,hgeometry⟩ :=
    f.forwardComponent_fixed_arc_all_endpoint_half_axis_charts hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a A P hA hAΩ hP hinterior harcs havoid hPfront hstraight
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  obtain ⟨hK,hE,hEK,hregular,hreal,haxis⟩ := hgeometry R hR hRN
  have hhalf : ∀ p : K,(p : ℂ) ∈ E → ∃ e : OpenPartialHomeomorph K NNReal,
      p ∈ e.source ∧ e p = 0 := by
    intro p hp
    obtain ⟨q,hpq,hq0,hq⟩ := haxis p hp
    exact MCWDClassification.halfline_chart_on_subtype_of_half_axis_coordinate q K p hpq hq0 hq
  refine ⟨hK,hE,hEK,hregular,hreal,hhalf,?_⟩
  intro p
  by_cases hp : (p : ℂ) ∈ E
  · exact Or.inr (hhalf p hp)
  · exact Or.inl (hreal p hp)

end WanderingDynamics.PlaneMeromorphicMap
