module
public import MCWDClassification.MeromorphicOriginalNetworkGoodRadii
public import MCWDClassification.MeromorphicNetworkPieceJordanFrontiers
public import MCWDClassification.MeromorphicTwoCellMetricGoodRadii
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- ONE null-radius package for the original source, EVERY actual native
sourcepiece and the SAME labelled source graph: source critical points
are avoided, full actual cell/circle intersections are finite, all source
frontiers have derived Jordan/axis certificates, and native graph/Euler
geometry is constructed. No source-chart, source-Jordan, source-metric
or finite-intersection conclusion is supplied as an input. -/
theorem forwardComponent_complete_native_good_radii_geometry
    {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoidBoundary : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hpair : Pairwise (Disjoint on A))
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (l u : ℂ) (hl : l ∈ Ω \ ⋃ i,A i) (hu : u ∈ Ω \ ⋃ i,A i)
    (hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u))
    (hCells : connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) =
      {connectedComponentIn (Ω \ ⋃ i,A i) l,connectedComponentIn (Ω \ ⋃ i,A i) u}) (a : ℂ)
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧ ∀ R : ℝ,0 < R → R ∉ N → ‖a‖ < R →
      let U := (f.forwardComponent z n : Set ℂ)
      let W := U ∩ f.representative ⁻¹' Ω
      let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
      let H := EremenkosConjecture.complexPlaneHomeomorph
      (∀ v ∈ U,‖v‖ = R → deriv f.representative v ≠ 0) ∧
      (∀ b : ℂ,(frontier (U ∩ f.representative ⁻¹'
        connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite) ∧
      (∀ x ∈ C \ K,
          let D := connectedComponentIn (C \ K) x
          IsCompact (frontier D) ∧
            (∀ v ∈ frontier D,∃ e : OpenPartialHomeomorph ℂ ℂ,v ∈ e.source ∧ e v = 0 ∧
              ∀ w ∈ e.source,w ∈ frontier D ↔ (e w).re = 0) ∧
            (∀ v : frontier D,∃ e : OpenPartialHomeomorph (frontier D) ℝ,v ∈ e.source) ∧
            ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier D ∧
              (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
              (∀ C ∈ b,∀ D' ∈ b,C ≠ D' → Disjoint C D')) ∧
      (IsCompact (frontier C) ∧
      (∀ v ∈ frontier C,∃ e : OpenPartialHomeomorph ℂ ℂ,v ∈ e.source ∧ e v = 0 ∧
        ∀ w ∈ e.source,w ∈ frontier C ↔ (e w).re = 0) ∧
      (∀ v : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,v ∈ e.source) ∧
      ∃ b : Finset (Set ℂ),(⋃ D ∈ b,D) = frontier C ∧
        (∀ D ∈ b,TauCeti.IsJordanCurve D) ∧
        (∀ D ∈ b,∀ E ∈ b,D ≠ E → Disjoint D E) ∧
      IsOpen C ∧ IsConnected C ∧ IsCompact K ∧
      ∃ (T : ι → Finset (Set Plane)) (F : Finset (Set Plane)),
        (∀ i,(⋃ D ∈ T i,D) = H '' (closure C ∩ f.representative ⁻¹' A i)) ∧
        (⋃ D ∈ F,D) = H '' K ∧ (∀ D ∈ F,∃! i,D ∈ T i) ∧
        (∀ D ∈ F,∃ p q,p ≠ q ∧ IsArcBetween D p q ∧
          p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ D \ {p,q} ⊆ H '' C) ∧
        (∀ D ∈ F,∀ D' ∈ F,D ≠ D' → Disjoint D D') ∧
        (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
          p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) ∧
        (connectedComponentIn (C \ K) '' (C \ K)).Finite ∧
        ∃ Q : Graph (Set C) (Set Plane),Q.Finite ∧ Q.Connected ∧
          V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
            ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ∧
          E(Q) = (F : Set (Set Plane)) ∧
          (∀ D S,Q.Inc D S ↔ D ∈ F ∧ S ∈ V(Q) ∧
            (Subtype.val : C → ℂ) ⁻¹' (H.symm '' D) ⊆ frontier S) ∧
          E(Q).ncard = F.card ∧
          V(Q).ncard = (connectedComponentIn (C \ K) '' (C \ K)).ncard ∧
          (E(Q).ncard : ℤ)-V(Q).ncard ≤ ((MCWDClassification.sphereConnectivity C).toNat : ℤ)-2) := by
  obtain ⟨No,hNo,h0o,hOriginal⟩ := f.forwardComponent_original_network_good_radii_geometry
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront hPoly havoidBoundary a ha A hAΩ
    p q hpoly harc hinterior havoid hends hpair
  obtain ⟨Np,hNp,_h0p,hPieces⟩ := f.forwardComponent_network_pieces_good_radii_jordan_frontiers
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront hPoly havoidBoundary A p q hAΩ
    hpoly harc hinterior hends hpair havoid l u hl hu hne htraces hCells
  obtain ⟨Nm,hNm,_h0m,hMetric⟩ := f.forwardComponent_two_cell_metric_good_radii
    hn hz n hΩ hΩk hΩV s hJ hdis hfront hPoly havoidBoundary A p q hpoly harc
    hinterior hpair havoid l u hCells
  refine ⟨No ∪ (Np ∪ Nm),measure_union_null hNo (measure_union_null hNp hNm),Or.inl h0o,?_⟩
  intro R hR hRN haR
  dsimp only
  have hO : R ∉ No := fun h => hRN (Or.inl h)
  have hP : R ∉ Np := fun h => hRN (Or.inr (Or.inl h))
  have hM : R ∉ Nm := fun h => hRN (Or.inr (Or.inr h))
  exact ⟨(hMetric R hR hM).1,(hMetric R hR hM).2,
    hPieces R hR hP a,hOriginal R hR hO haR⟩
end WanderingDynamics.PlaneMeromorphicMap
