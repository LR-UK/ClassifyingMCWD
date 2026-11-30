module
public import MCWDClassification.PolygonalArcComplexVertexData
public import MCWDClassification.MeromorphicRealizedPolygonalCorners
public import MCWDClassification.MeromorphicRealizedPolygonalAxis
public import MCWDClassification.MeromorphicLiftedCrosscutEndpointCharts
public import MCWDClassification.PolygonalPreimageArcCharts

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Extend the ACTUAL good-radius compact lifted-arc factory to an original
realized POLYGONAL arc. Finite ALL target vertices govern analytic Sard and
radius avoidance; ONLY the TWO TRUE target endpoints enter source E.
Interior vertices have derived full real-line charts, never assumed
analyticity or half-line charts. The original compact K is retained. -/
theorem forwardComponent_polygonal_arc_compact_real_charts
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ)
    (A : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω)
    {m : ℕ} (B : PreArc m)
    (htarget : EremenkosConjecture.complexPlaneHomeomorph '' A = B.carrier)
    (hinterior : A \ {EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0),
      EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1))} ⊆ Ω)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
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
        ∀ p ∈ K ∩ sphere (0 : ℂ) R,f.representative p ∉ Q ∧
          ∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
            ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0 ∧ (q w).im ≤ 0 := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P : Set ℂ := {H.symm (B.vertex 0),H.symm (B.vertex (m+1))}
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  have hP : P.Finite := toFinite _
  obtain ⟨hQ,hPQ,hQinternal⟩ := MCWDClassification.preArc_complex_finite_vertex_markers B
  have hpre : H ⁻¹' B.carrier = A := by rw [←htarget,preimage_image_eq _ H.injective]
  have hregA : ∀ y ∈ A,y ∉ Q → FunctionTheory.HasRegularAnalyticArcAt A y := by
    intro y hy hyQ
    have hyB : H y ∈ B.carrier := by
      change y ∈ H ⁻¹' B.carrier
      rw [hpre]
      exact hy
    have hh := MCWDClassification.preArc_complex_nonvertex_regular_analytic B hyB hyQ
    rwa [hpre] at hh
  have hregAQ : ∀ y ∈ A \ Q,FunctionTheory.HasRegularAnalyticArcAt (A \ Q) y := by
    intro y hy
    exact MCWDClassification.hasRegularAnalyticArcAt_sdiff_finite (hregA y hy.1 hy.2) hQ hy.2
  obtain ⟨N,hN,hzero,hgood⟩ := f.forwardComponent_finite_target_arcs_null_transverse_radii
    hn hz n hΩk hΩV {A} Q hQ (by simpa using hA) (by simpa using hAΩ)
    (by simpa using hregAQ) (by simpa using havoid)
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : IsOpen C := (hW.inter isOpen_ball).connectedComponentIn
  obtain ⟨hCk,hCr,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hAk : IsCompact A := hΩk.of_isClosed_subset hA hAΩ
  have hK : IsCompact K := MCWDClassification.compact_regular_closed_target_preimage f hCk hCr hAk
  have hKU : K ⊆ U := by
    intro p hp
    have hpclW : p ∈ closure W := closure_mono
      ((connectedComponentIn_subset _ _).trans inter_subset_left) hp.1
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV] at hpclW
    exact hpclW.1
  have hdata := hgood R hRN A (Finset.mem_singleton_self A)
  have hEK : E ⊆ K := union_subset inter_subset_left inter_subset_left
  have hEf : E.Finite := by
    apply Set.Finite.union
    · exact (f.finite_preimage_compact_regular hn hCk hCr hP).subset
        (fun p hp => ⟨hp.1.1,hp.2⟩)
    · exact hdata.1.subset (fun p hp => ⟨⟨hKU hp.1,hp.1.2⟩,hp.2⟩)
  have hpInterior : ∀ p ∈ K,p ∉ E → p ∈ C := by
    intro p hp hpE
    have hpP : f.representative p ∉ P := fun h => hpE (Or.inl ⟨hp,h⟩)
    have hpR : p ∉ sphere (0 : ℂ) R := fun h => hpE (Or.inr ⟨hp,h⟩)
    have hpW : p ∈ W := ⟨hKU hp,hinterior ⟨hp.2,hpP⟩⟩
    by_contra hnot
    have hpfront : p ∈ frontier C := by rw [hC.frontier_eq];exact ⟨hp.1,hnot⟩
    exact hpR (f.forwardComponent_target_radial_cut_relative_frontier hz n hΩ a R ⟨hpfront,hpW⟩)
  have hregular : ∀ p ∈ K,p ∉ E → f.representative p ∉ Q → FunctionTheory.HasRegularAnalyticArcAt K p := by
    intro p hp hpE hpQ
    have hd : deriv f.representative p ≠ 0 := by
      intro he
      exact disjoint_left.mp havoid hp.2 ⟨p,⟨hKU hp,he⟩,rfl⟩
    exact MCWDClassification.closed_cut_target_preimage_regular_at_interior hC hQ
      (hpInterior p hp hpE) (f.analyticOnNhd_regularSet p (hCr hp.1)) hd hpQ
      (hregAQ _ ⟨hp.2,hpQ⟩)
  have haxis : ∀ p ∈ K,p ∉ E → ∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
      ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0 := by
    intro p hp hpE
    by_cases hpQ : f.representative p ∈ Q
    · have hpP : f.representative p ∉ P := fun h => hpE (Or.inl ⟨hp,h⟩)
      obtain ⟨i,hi,hpi⟩ := hQinternal (f.representative p) hpQ hpP
      have heq : H.symm (B.vertex (i+1)) = planeComplexEquiv (B.vertex (i+1)) := by
        have hh := MCWDClassification.polygon_planeComplexEquiv_complexPlaneHomeomorph (H.symm (B.vertex (i+1)))
        change planeComplexEquiv (H (H.symm (B.vertex (i+1)))) = H.symm (B.vertex (i+1)) at hh
        rw [H.apply_symm_apply] at hh
        exact hh.symm
      exact f.forwardComponent_realized_polygonal_interior_vertex_axis_chart
        hz n hΩ a R A havoid B htarget i hi (hpInterior p hp hpE) (hpi.trans heq)
    · obtain ⟨q,hpq,_,_,hq0,hqa⟩ := hregular p hp hpE hpQ
      exact ⟨q,hpq,hq0,hqa⟩
  have hplaque : ∀ p ∈ K,p ∉ E → Nonempty (MCWDClassification.TwoSidedCurvePlaque K p) := by
    intro p hp hpE
    obtain ⟨q,hpq,hq0,hqa⟩ := haxis p hp hpE
    exact MCWDClassification.nonempty_twoSidedCurvePlaque_of_axis_coordinate q hpq hq0 hqa
  refine ⟨hK,hEf,hEK,hpInterior,hregular,haxis,hplaque,?_,?_⟩
  · intro p hpE
    obtain ⟨q,hpq,_,hqa⟩ := haxis p p.property hpE
    exact MCWDClassification.real_chart_on_subtype_of_axis_coordinate q K p hpq hqa
  · intro p hp
    have hpfull : p ∈ (U ∩ f.representative ⁻¹' A) ∩ sphere (0 : ℂ) R :=
      ⟨⟨hKU hp.1,hp.1.2⟩,hp.2⟩
    obtain ⟨hpQ,htrans⟩ := hdata.2 p hpfull
    have hpP : f.representative p ∉ P := fun hh => hpQ (hPQ hh)
    have hpW : p ∈ W := ⟨hKU hp.1,hinterior ⟨hp.1.2,hpP⟩⟩
    exact ⟨hpQ,MCWDClassification.closed_radial_cut_preimage_half_axis_at_circle
      (f.forwardComponent z n).isOpen hW inter_subset_left hQ a hR hp.1.1 hpW hp.2 hpQ
      (f.analyticOnNhd_regularSet p (hCr hp.1.1)).continuousAt htrans⟩

end WanderingDynamics.PlaneMeromorphicMap


