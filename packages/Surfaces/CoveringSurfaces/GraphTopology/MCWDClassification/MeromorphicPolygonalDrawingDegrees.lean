module
public import MCWDClassification.MeromorphicPolygonalVertexValence
public import MCWDClassification.ExplicitUnitCarrierDegrees

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies unitInterval
open scoped Topology Graph
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Construct the ACTUAL named primal drawing from the SAME actual subdivision
whose carrier valences were derived from real/half-line charts. Endpoint
vertices have degree1 and all other vertices degree2. Looplessness follows
from exact incidence and injective unit arcs; no drawing/degree/no-cycle
conclusion is supplied as a premise. All actual carriers, names and literal
unit parametrizations remain. This is NOT the dual graph or Euler matching. -/
theorem forwardComponent_polygonal_arc_actual_primal_drawing_with_degrees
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
        let H := EremenkosConjecture.complexPlaneHomeomorph
        IsCompact K ∧ E.Finite ∧ E ⊆ K ∧
        (∀ p ∈ K,p ∉ E → p ∈ C) ∧
        (∀ p ∈ K,p ∉ E → f.representative p ∉ Q → FunctionTheory.HasRegularAnalyticArcAt K p) ∧
        (∀ p ∈ K,p ∉ E → ∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
          ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0) ∧
        (∀ p ∈ K,p ∉ E → Nonempty (MCWDClassification.TwoSidedCurvePlaque K p)) ∧
        (∀ p : K,(p : ℂ) ∉ E → ∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∧
        (∀ p : K,(p : ℂ) ∈ E → ∃ e : OpenPartialHomeomorph K NNReal,
          p ∈ e.source ∧ e p = 0) ∧
        (∀ p : K,(∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∨
          (∃ e : OpenPartialHomeomorph K NNReal,p ∈ e.source ∧ e p = 0)) ∧
        ∃ (V : Finset K) (F : Finset (Set K))
          (G : Graph Plane (Set K)) (d : Set K → ℝ → Plane),
          E ⊆ (Subtype.val : K → ℂ) '' (V : Set K) ∧ (⋃ B ∈ F,B) = univ ∧
          G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = H '' K ∧
          V(G) = H '' ((Subtype.val : K → ℂ) '' (V : Set K)) ∧ E(G) = (F : Set (Set K)) ∧
          (∀ B x,G.Inc B x ↔ B ∈ F ∧ (x = d B 0 ∨ x = d B 1)) ∧
          (∀ p ∈ E,H p ∈ V(G)) ∧
          (∀ B x,¬ G.IsLoopAt B x) ∧
          (∀ p ∈ V,G.degree (H (p : ℂ)) = if (p : ℂ) ∈ E then 1 else 2) ∧
          (∀ x ∈ V(G),G.degree x = 1 ∨ G.degree x = 2) ∧
          (∀ x ∈ V(G),0 < G.degree x ∧ G.degree x ≤ 2) ∧
          (∀ B ∈ F,d B '' I = H '' ((Subtype.val : K → ℂ) '' B) ∧
            d B '' Ioo 0 1 = H '' ((Subtype.val : K → ℂ) '' (B \ (V : Set K)))) ∧
          ∀ B ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
            B = δ '' Icc 0 1 ∧ B \ (V : Set K) = δ '' Ioo 0 1 ∧
            (∀ t,d B t = H (δ t : ℂ)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P : Set ℂ := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  obtain ⟨N,hN,hzero,hgeometry⟩ :=
    f.forwardComponent_polygonal_arc_finite_subdivision_with_vertex_valence hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a A hA hAΩ B htarget hinterior havoid hends
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨hK,hE,hEK,hinside,hregular,haxis,hplaque,hreal,hhalf,hcharts,V,F,hEV,hvertex,hcover,hcert,hpair,hvalOne,hvalTwo⟩ :=
    hgeometry R hR hRN
  let e : K → Plane := fun p => H (p : ℂ)
  have he : Continuous e := H.continuous.comp continuous_subtype_val
  have hei : Injective e := fun p q hpq => Subtype.val_injective (H.injective hpq)
  have hc : ∀ B ∈ F,∃ (γ : ℝ → K) (p q : ℝ),p < q ∧
      ContinuousOn γ (Icc p q) ∧ InjOn γ (Icc p q) ∧
      B = γ '' Icc p q ∧ B \ (V : Set K) = γ '' Ioo p q ∧
      γ p ≠ γ q ∧ γ p ∈ V ∧ γ q ∈ V := by
    intro B hB
    obtain ⟨_,_,_,_,_,_,_,γ,p,q,hpq,hc,hi,hclosed,hopen,_,hne,hv0,hv1⟩ := hcert B hB
    exact ⟨γ,p,q,hpq,hc,hi,hclosed,hopen,hne,hv0,hv1⟩
  obtain ⟨G,d,hfin,hdraw,hpoint,hV,hF,hInc,himages,hparams⟩ :=
    MCWDClassification.exists_named_primal_drawing_of_explicit_interval_subdivision e he hei
      V F hcover hc (fun B hB D hD hne => (hpair B hB D hD hne).2)
  have hrange : range e = H '' K := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩;exact ⟨p,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩;exact ⟨⟨p,hp⟩,rfl⟩
  have hV' : V(G) = H '' ((Subtype.val : K → ℂ) '' (V : Set K)) := by
    rw [Set.image_image]
    exact hV
  have hmarked : ∀ p ∈ E,H p ∈ V(G) := by
    intro p hp
    rw [hV']
    exact ⟨p,hEV hp,rfl⟩
  let : G.Finite := hfin
  have hdi : ∀ B ∈ F,InjOn (d B) (Icc 0 1) := by
    intro B hB
    obtain ⟨δ,_,hi,_,_,hm,_⟩ := hparams B hB
    intro p hp q hq heq
    apply hi hp hq
    apply hei
    rw [←hm p,←hm q]
    exact heq
  have hloop : ∀ B x,¬ G.IsLoopAt B x :=
    Graph.not_isLoopAt_of_exact_unit_arc_incidence F d hInc hdi
  have hdegrees : ∀ p ∈ V,G.degree (e p) = if (p : ℂ) ∈ E then 1 else 2 := by
    intro p hp
    split_ifs with hpE
    · exact MCWDClassification.degree_eq_one_of_unique_incident_explicit_carrier
        e hei V F G d hInc hparams hp (hvalOne p hp hpE)
    · exact MCWDClassification.degree_eq_two_of_two_incident_explicit_carriers
        e hei V F G d hInc hparams hp (hvalTwo p hp hpE)
  have hvalues : ∀ x ∈ V(G),G.degree x = 1 ∨ G.degree x = 2 := by
    intro x hx
    have hxImage : x ∈ e '' (V : Set K) := by rw [←hV];exact hx
    obtain ⟨p,hpV,rfl⟩ := hxImage
    have hpdeg := hdegrees p hpV
    split_ifs at hpdeg
    · exact Or.inl hpdeg
    · exact Or.inr hpdeg
  have hbounds : ∀ x ∈ V(G),0 < G.degree x ∧ G.degree x ≤ 2 := by
    intro x hx
    rcases hvalues x hx with h1 | h2 <;> omega
  refine ⟨hK,hE,hEK,hinside,hregular,haxis,hplaque,hreal,hhalf,hcharts,V,F,G,d,hEV,hcover,
    hfin,hdraw,hpoint.trans hrange,hV',hF,hInc,hmarked,hloop,hdegrees,hvalues,hbounds,?_,hparams⟩
  intro B hB
  obtain ⟨hclosed,hopen⟩ := himages B hB
  constructor
  · rw [Set.image_image];exact hclosed
  · rw [Set.image_image];exact hopen

end WanderingDynamics.PlaneMeromorphicMap

