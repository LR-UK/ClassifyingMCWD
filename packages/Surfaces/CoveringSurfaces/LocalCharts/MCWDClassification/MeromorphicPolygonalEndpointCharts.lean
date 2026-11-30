module
public import MCWDClassification.MeromorphicPolygonalCompactArcCharts
public import MCWDClassification.MeromorphicTargetEndpointHalfAxis

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Every TRUE endpoint of the SAME compact polygonal lift has an actual
half-axis chart. Target endpoint germs are DERIVED from the original
PreArc; finite INTERIOR vertices stay full real-line points and are used
only in the common null-radius/analytic marker set Q. -/
theorem forwardComponent_polygonal_arc_all_endpoint_charts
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
        ∀ p ∈ E,∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
          ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0 ∧ (q w).im ≤ 0 := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P : Set ℂ := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  have hpre : H ⁻¹' B.carrier = A := by rw [←htarget,preimage_image_eq _ H.injective]
  obtain ⟨_,hPQ,_⟩ := MCWDClassification.preArc_complex_finite_vertex_markers B
  obtain ⟨hg0,hg1⟩ := MCWDClassification.preArc_complex_endpoint_segment_germs B
  have hg0A : ∀ᶠ y in 𝓝 (H.symm (B.vertex 0)),y ∈ A ↔
      y ∈ segment ℝ (H.symm (B.vertex 0)) (H.symm (B.vertex 1)) := by
    change ∀ᶠ y in 𝓝 (H.symm (B.vertex 0)),y ∈ H ⁻¹' B.carrier ↔ _ at hg0
    rwa [hpre] at hg0
  have hg1A : ∀ᶠ y in 𝓝 (H.symm (B.vertex (m+1))),y ∈ A ↔
      y ∈ segment ℝ (H.symm (B.vertex (m+1))) (H.symm (B.vertex m)) := by
    change ∀ᶠ y in 𝓝 (H.symm (B.vertex (m+1))),y ∈ H ⁻¹' B.carrier ↔ _ at hg1
    rwa [hpre] at hg1
  have hstraight : ∀ y ∈ P,∃ b : ℂ,y ≠ b ∧
      ∀ᶠ w in 𝓝 y,w ∈ A ↔ w ∈ segment ℝ y b := by
    intro y hy
    rcases hy with rfl | hy
    · exact ⟨H.symm (B.vertex 1),H.symm.injective.ne (B.vertex_ne (i := 0)),hg0A⟩
    · rcases hy with rfl
      exact ⟨H.symm (B.vertex m),H.symm.injective.ne (B.vertex_inj.ne (by omega)),hg1A⟩
  have hPfront : A ∩ P ⊆ frontier Ω := by
    rintro y ⟨_,hy⟩
    rcases hy with rfl | hy
    · exact hends.1
    · rcases hy with rfl
      exact hends.2
  obtain ⟨N,hN,hzero,hgeometry⟩ := f.forwardComponent_polygonal_arc_compact_real_charts
    hn hz n hΩ hΩk hΩV a A hA hAΩ B htarget hinterior havoid
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  obtain ⟨hK,hEf,hEK,hinside,hregular,haxis,hplaque,hreal,hcircle⟩ := hgeometry R hR hRN
  refine ⟨hK,hEf,hEK,hinside,hregular,haxis,hplaque,hreal,?_⟩
  intro p hp
  rcases hp with hptarget | hpcircle
  · have hpnotcircle : p ∉ sphere (0 : ℂ) R := by
      intro hh
      exact (hcircle p ⟨hptarget.1,hh⟩).1 (hPQ hptarget.2)
    obtain ⟨b,hb,hgerm⟩ := hstraight (f.representative p) hptarget.2
    exact f.forwardComponent_target_endpoint_lifted_half_axis hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a R hAΩ havoid hptarget.1.1 hptarget.1.2
      (hPfront ⟨hptarget.1.2,hptarget.2⟩) hpnotcircle b hb hgerm
  · exact (hcircle p hpcircle).2

end WanderingDynamics.PlaneMeromorphicMap

