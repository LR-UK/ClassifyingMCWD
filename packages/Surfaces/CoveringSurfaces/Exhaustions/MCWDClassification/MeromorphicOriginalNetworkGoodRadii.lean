module
public import MCWDClassification.MeromorphicPolygonalTargetRadialJordan
public import MCWDClassification.MeromorphicPolygonalNetworkSourceEuler
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- ONE actual good-radius factory derives the ORIGINAL marked source
frontier charts/Jordan family AND the SAME whole lifted cut network and
its labelled native connected dual/Euler count. No source frontier chart,
source Jordan family, graph or combinatorial count is an input. No radius
or graph is reselected when the principal application uses this package. -/
theorem forwardComponent_original_network_good_radii_geometry
    {ι : Type*} [Fintype ι]
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ D ∈ s,TauCeti.IsJordanCurve D)
    (hdis : ∀ D ∈ s,∀ D' ∈ s,D ≠ D' → Disjoint D D')
    (hfront : frontier Ω = ⋃ D ∈ s,D)
    (hPoly : ∀ D ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' D)
    (hBoundary : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) (a : ℂ)
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (A : ι → Set ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hApair : Pairwise (Disjoint on A)) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧ ∀ R : ℝ,0 < R → R ∉ N → ‖a‖ < R →
      let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
      let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
      let H := EremenkosConjecture.complexPlaneHomeomorph
      IsCompact (frontier C) ∧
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
          (E(Q).ncard : ℤ)-V(Q).ncard ≤ ((MCWDClassification.sphereConnectivity C).toNat : ℤ)-2 := by
  obtain ⟨Nc,hNc,h0c,hSource⟩ := f.forwardComponent_polygonal_target_good_radii_jordan_frontiers
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront hPoly hBoundary
  obtain ⟨Ng,hNg,_h0g,hNetwork⟩ := f.forwardComponent_polygonal_network_source_dual_euler
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront a ha A hAΩ p q hpoly harc hinterior havoid hends hApair
  refine ⟨Nc ∪ Ng,measure_union_null hNc hNg,Or.inl h0c,?_⟩
  intro R hR hRN haR
  dsimp only
  obtain ⟨hCompact,hAxes,hCharts,b,hCover,hBJ,hBDis⟩ := hSource R hR (fun h => hRN (Or.inl h)) a
  refine ⟨hCompact,hAxes,hCharts,b,hCover,hBJ,hBDis,?_⟩
  exact hNetwork R hR (fun h => hRN (Or.inr h)) haR hCharts
end WanderingDynamics.PlaneMeromorphicMap
