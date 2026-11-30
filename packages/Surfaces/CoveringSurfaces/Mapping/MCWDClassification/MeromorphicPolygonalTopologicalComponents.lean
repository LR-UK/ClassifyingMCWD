module
public import MCWDClassification.MeromorphicPolygonalGraphComponents
public import MCWDClassification.NamedDrawingTopologicalComponents

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies unitInterval
open scoped Topology Graph
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME actual lifted-crosscut drawing has a CONSTRUCTED finite disjoint
family of genuine arcs/Jordan curves which are EXACTLY the topological
components of its physical carrier. Original graph components coincide with
those components. Both realization and component equality are derived, not
assumed. Cycles remain allowed; no geometric no-cycle or dual/Euler result
is asserted. All earlier actual graph, names and unit parameters are retained. -/
theorem forwardComponent_polygonal_arc_topological_arc_jordan_components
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
          (∀ u ∈ V(G),let J := G.induce (G.component u)
            J.Finite ∧ J.Connected ∧ J.IsDrawing d ∧
            (∀ x ∈ V(J),J.degree x = G.degree x) ∧
            ((∃ p q L,p ≠ q ∧ J.IsPathGraph p L q) ∨
              ∃ e p q D,p ≠ q ∧ J.IsCycleThrough e p q D ∧
                V(J) = J.walkVertices p D ∧ E(J) = {a | a ∈ e :: D})) ∧
          (∃ T : Finset (Set Plane),(⋃ B ∈ T,B) = H '' K ∧
            (∀ B ∈ T,(∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween B p q) ∨ Schoenflies.IsJordanCurve B) ∧
            (∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D) ∧
            (∀ B ∈ T,∀ x ∈ B,connectedComponentIn (H '' K) x = B) ∧
            ∀ u ∈ V(G),∀ x ∈ Graph.pointSet (G.induce (G.component u)) d,
              connectedComponentIn (H '' K) x = Graph.pointSet (G.induce (G.component u)) d) ∧
          (∀ B ∈ F,d B '' I = H '' ((Subtype.val : K → ℂ) '' B) ∧
            d B '' Ioo 0 1 = H '' ((Subtype.val : K → ℂ) '' (B \ (V : Set K)))) ∧
          ∀ B ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
            B = δ '' Icc 0 1 ∧ B \ (V : Set K) = δ '' Ioo 0 1 ∧
            (∀ t,d B t = H (δ t : ℂ)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P : Set ℂ := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  obtain ⟨N,hN,hzero,hgeometry⟩ :=
    f.forwardComponent_polygonal_arc_actual_primal_graph_components hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a A hA hAΩ B htarget hinterior havoid hends
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨hK,hE,hEK,hinside,hregular,haxis,hplaque,hreal,hhalf,hcharts,V,F,G,d,hEV,hcover,hfin,hdraw,hpoint,
    hV,hF,hInc,hmarked,hloop,hdegrees,hvalues,hbounds,hcomponents,himages,hparams⟩ := hgeometry R hR hRN
  let : G.Finite := hfin
  obtain ⟨T,hTcover,hTgeom,hTpair,hTcomponents,hTgraph⟩ :=
    hdraw.exists_finite_arc_jordan_topological_components
      (fun x hx => (hbounds x hx).1) (fun x hx => (hbounds x hx).2)
  have hfamily : ∃ T : Finset (Set Plane),(⋃ B ∈ T,B) = H '' K ∧
      (∀ B ∈ T,(∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween B p q) ∨ Schoenflies.IsJordanCurve B) ∧
      (∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D) ∧
      (∀ B ∈ T,∀ x ∈ B,connectedComponentIn (H '' K) x = B) ∧
      ∀ u ∈ V(G),∀ x ∈ Graph.pointSet (G.induce (G.component u)) d,
        connectedComponentIn (H '' K) x = Graph.pointSet (G.induce (G.component u)) d := by
    refine ⟨T,hTcover.trans hpoint,hTgeom,hTpair,?_,?_⟩
    · intro B hB x hx
      rw [←hpoint]
      exact hTcomponents B hB x hx
    · intro u hu x hx
      rw [←hpoint]
      exact hTgraph u hu x hx
  exact ⟨hK,hE,hEK,hinside,hregular,haxis,hplaque,hreal,hhalf,hcharts,V,F,G,d,hEV,hcover,hfin,hdraw,hpoint,
    hV,hF,hInc,hmarked,hloop,hdegrees,hvalues,hbounds,hcomponents,hfamily,himages,hparams⟩

end WanderingDynamics.PlaneMeromorphicMap
