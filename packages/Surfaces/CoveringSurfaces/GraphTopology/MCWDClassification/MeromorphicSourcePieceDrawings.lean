module
public import MCWDClassification.ChartedBoundaryProperCrosscutDrawing
public import MCWDClassification.MeromorphicProperCrosscutComponents
public import MCWDClassification.MeromorphicChartedLengthAreaCuts
public import MCWDClassification.ComplexCompactRealChartJordanFamily

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies unitInterval
open scoped Topology Graph ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- On the SAME actual cofinal length-area cuts, CONSTRUCT the finite curved
boundary-plus-lifted-crosscut drawing and prove EXACT face/source-piece
matching. Source frontier charts, subdivision, finite proper arcs and drawing
are all derived from the actual map. Old boundary edges and literal cut
carrier names are retained. No polygonal source replacement, dual graph,
face count or Euler/crosscut inequality is assumed or claimed. -/
theorem forwardComponent_straight_arc_source_piece_drawings
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B)
    (hcircle : ∀ B ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (havoidBoundary : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A P : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω) (hP : P.Finite)
    (hinterior : A \ P ⊆ Ω)
    (harcs : ∀ y ∈ A \ P,FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hPfront : A ∩ P ⊆ frontier Ω)
    (hstraight : ∀ y ∈ A ∩ P,∃ b : ℂ,y ≠ b ∧
      ∀ᶠ w in 𝓝 y,w ∈ A ↔ w ∈ segment ℝ y b)
    {α β : ℂ} (hαβ : α ≠ β) (hAseg : A ⊆ segment ℝ α β)
    (M : Set ℝ) (hM : volume M = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := fun r => connectedComponentIn (W ∩ ball (0 : ℂ) r) a
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral ((frontier (C r) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in C r,δ w ^ 2
    ∃ r : ℕ → ℝ,(∀ k,0 < r k ∧ r k ∉ M ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) ∧
      ∀ k,
        let K := closure (C (r k)) ∩ f.representative ⁻¹' A
        let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) (r k))
        let H := EremenkosConjecture.complexPlaneHomeomorph
        let D := H '' C (r k)
        ∃ T : Finset (Set Plane),(⋃ B ∈ T,B) = H '' K ∧
          (∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
            p ∈ H '' frontier (C (r k)) ∧ q ∈ H '' frontier (C (r k)) ∧
            B \ {p,q} ⊆ D ∧ B ∩ H '' E = {p,q}) ∧
          (∀ B ∈ T,∀ B' ∈ T,B ≠ B' → Disjoint B B') ∧
          (∀ B ∈ T,∀ x ∈ B,connectedComponentIn (H '' K) x = B) ∧
          ∃ (G : Graph Plane (Set (frontier D))) (d : Set (frontier D) → ℝ → Plane)
            (J : Graph Plane (Set (frontier D) ⊕ Set Plane))
            (e : (Set (frontier D) ⊕ Set Plane) → ℝ → Plane),
            G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = H '' frontier (C (r k)) ∧
            J.Finite ∧ J.IsDrawing e ∧ V(J) = V(G) ∧
            E(J) = Sum.inl '' E(G) ∪ Sum.inr '' (T : Set (Set Plane)) ∧
            Graph.pointSet J e = (H '' frontier (C (r k))) ∪ ⋃ B ∈ T,B ∧
            (∀ b t,e (Sum.inl b) t = d b t) ∧
            (∀ B ∈ T,e (Sum.inr B) '' I = B) ∧
            ∀ x ∈ D \ ⋃ B ∈ T,B,
              Graph.face J e x = connectedComponentIn (D \ ⋃ B ∈ T,B) x := by
  obtain ⟨N,hN,_,hproper⟩ := f.forwardComponent_straight_arc_proper_crosscut_components
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront a A P hA hAΩ hP hinterior harcs havoid
      hPfront hstraight hαβ hAseg
  obtain ⟨r,hr,htop,hlim,hcharted⟩ := f.forwardComponent_charted_length_area_cuts
    hn hz n hΩ hΩc hΩk hΩV ha s hJ hdis hfront hcircle havoidBoundary
      (M ∪ N) (measure_union_null hM hN)
  refine ⟨r,fun k => ⟨(hr k).1,fun h => (hr k).2.1 (Or.inl h),(hr k).2.2⟩,htop,hlim,?_⟩
  intro k
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) (r k)) a
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let D := H '' C
  obtain ⟨T,hunion,hcuts,hpair,hcomponents⟩ :=
    hproper (r k) (hr k).1 (fun h => (hr k).2.1 (Or.inr h))
  obtain ⟨hcompact,hcharts,_⟩ := hcharted k
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  have hD : IsOpen D := H.isOpenMap C hC
  have hFD : frontier D = H '' frontier C := (H.image_frontier C).symm
  have hK : IsCompact (frontier D) := hFD.symm ▸ hcompact.image H.continuous
  have hchartsD : ∀ x : frontier D,∃ e : OpenPartialHomeomorph (frontier D) ℝ,x ∈ e.source := by
    rw [hFD]
    exact MCWDClassification.real_charts_image_homeomorph H (frontier C) hcharts
  have hproperD : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ frontier D ∧ q ∈ frontier D ∧ B \ {p,q} ⊆ D := by
    intro B hB
    obtain ⟨p,q,hpq,harc,hp,hq,hint,_⟩ := hcuts B hB
    exact ⟨p,q,hpq,harc,hFD.symm ▸ hp,hFD.symm ▸ hq,hint⟩
  obtain ⟨G,d,J,e,hGfin,hGdraw,hGpoint,hJfin,hJdraw,hV,hE,hJpoint,hold,hnew,hface⟩ :=
    MCWDClassification.exists_actual_boundary_crosscut_drawing_with_source_faces hD hK hchartsD T hproperD hpair
  exact ⟨T,hunion,hcuts,hpair,hcomponents,G,d,J,e,hGfin,hGdraw,hGpoint.trans hFD,
    hJfin,hJdraw,hV,hE,hJpoint.trans (congrArg (fun S : Set Plane => S ∪ ⋃ B ∈ T,B) hFD),
    hold,hnew,hface⟩

end WanderingDynamics.PlaneMeromorphicMap


