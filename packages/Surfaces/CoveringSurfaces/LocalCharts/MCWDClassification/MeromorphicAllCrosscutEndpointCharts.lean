module
public import MCWDClassification.MeromorphicTargetEndpointHalfAxis

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual closed-cut lift of a target crosscut with ordinary straight
endpoint germs has analytic interior charts and HALF-AXIS charts at EVERY
one of its finitely many possible endpoints. Both target-boundary and
cutting-circle endpoints are covered, with one constructed null radius set.
No source endpoint chart, source atlas or finite interval decomposition is
supplied as a hypothesis. This is the local input to that later decomposition. -/
theorem forwardComponent_fixed_arc_all_endpoint_half_axis_charts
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
        ∀ p ∈ E,∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
          ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0 ∧ (q w).im ≤ 0 := by
  obtain ⟨N,hN,hzero,hgeometry⟩ :=
    f.forwardComponent_fixed_arc_compact_cut_endpoint_charts hn hz n hΩ hΩk hΩV a
      A P hA hAΩ hP hinterior harcs havoid
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  obtain ⟨hK,hE,hEK,hregular,hcharts,hcircle⟩ := hgeometry R hR hRN
  refine ⟨hK,hE,hEK,hregular,hcharts,?_⟩
  intro p hp
  rcases hp with hptarget | hpcircle
  · have hpnotcircle : p ∉ sphere (0 : ℂ) R := by
      intro hhit
      exact (hcircle p ⟨hptarget.1,hhit⟩).1 hptarget.2
    obtain ⟨b,hb,hgerm⟩ := hstraight (f.representative p) ⟨hptarget.1.2,hptarget.2⟩
    exact f.forwardComponent_target_endpoint_lifted_half_axis hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a R hAΩ havoid hptarget.1.1 hptarget.1.2
      (hPfront ⟨hptarget.1.2,hptarget.2⟩) hpnotcircle b hb hgerm
  · exact (hcircle p hpcircle).2

end WanderingDynamics.PlaneMeromorphicMap
