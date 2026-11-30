module
public import MCWDClassification.MeromorphicCompleteNativeGoodRadii
public import MCWDClassification.MeromorphicNativeOriginalFreeBoundaryPrincipal
public import MCWDClassification.MeromorphicCompactSupportCircleLength
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies MCWDClassification
open scoped Topology Graph ENNReal BigOperators
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap
/-- A COMPLETE good-radius principal consumer. One derived null set gives
all original-source and EVERY native-piece Jordan/chart/critical/finite-hit
certificates, and the SAME labelled native graph. The literal original
circleL is finite by compact regular support. With h fixed BEFORE R, ONLY
the ordinary uniform native free-boundary means remain as a local callback;
no source certificate, graph length identity, area or principal bound is input. -/
theorem forwardComponent_complete_native_principal_of_free_boundary_means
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
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (hreg : ∀ x ∈ sphereComplement Ω,
      ∃ y ∈ sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (sphereComplement Ω) x)
    (hSourceFinite : sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    (ζ d : ι → ℂ) (r : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hr : ∀ i,0 < r i)
    (hq : 2 < Fintype.card ι) (h : ℝ) (hh : 0 ≤ h) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧ ∀ R : ℝ,0 < R → R ∉ N → ‖a‖ < R →
      let U := (f.forwardComponent z n : Set ℂ)
      let W := U ∩ f.representative ⁻¹' Ω
      let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
      let H := EremenkosConjecture.complexPlaneHomeomorph
      let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
      let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
      let ρ := U.indicator (fun y => ENNReal.ofReal (δ y))
      let L := TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R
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
          (E(Q).ncard : ℤ)-V(Q).ncard ≤ ((MCWDClassification.sphereConnectivity C).toNat : ℤ)-2 ∧
          L < ∞ ∧
        ((∀ x (hx : x ∈ C \ K),∀ i,
          |(∫ y in connectedComponentIn (C \ K) x,δ y^2)/
              (∫⁻ y in connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x),σ y).toReal -
            (∑ B ∈ (T i).filter (fun B => Q.Inc B
              (connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C))),
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i))
                (f.representative '' (H.symm '' B))).toReal /
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ).toReal)| ≤
            h*(TauCeti.circleLIntegral ((frontier (connectedComponentIn (C \ K) x) ∩
              f.representative ⁻¹' (connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x))).indicator ρ) 0 R).toReal) →
        (∫ y in C,δ y^2) ≤ 12*(∫⁻ y in Ω,σ y).toReal*
          ((MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ) +
          (∫⁻ y in Ω,σ y).toReal*
            (4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*h*L.toReal)) := by
  classical
  let plane := EremenkosConjecture.complexPlaneHomeomorph
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : plane.symm '' (plane '' A i) = A i := plane.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image plane.symm.continuous)).isClosed
  have hAclosed : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  obtain ⟨N,hN,h0,hGood⟩ := f.forwardComponent_complete_native_good_radii_geometry
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront hPoly havoidBoundary A p q hAΩ hpoly harc
    hinterior hends hpair havoid l u hl hu hne htraces hCells a ha
  refine ⟨N,hN,h0,?_⟩
  intro R hR hRN haR
  dsimp only
  obtain ⟨hCritical,hHits,hPieces,hFrontK,hAxis,hCharts,b,hBCover,hBJ,hBDis,hC,hCc,hK,
    T,F,hTi,hF,hLabels,hProper,hFPair,hKAxis,hPartsFinite,Q,hQFinite,hQConnected,hQV,hQE,
    hQInc,hEdgeCount,hVertexCount,hEuler⟩ := hGood R hR hRN haR
  have hL := f.forwardComponent_compact_target_radial_free_circle_length_finite hn hz n hΩk hΩV a R
  refine ⟨hCritical,hHits,hPieces,hFrontK,hAxis,hCharts,b,hBCover,hBJ,hBDis,hC,hCc,hK,
    T,F,hTi,hF,hLabels,hProper,hFPair,hKAxis,hPartsFinite,Q,hQFinite,hQConnected,hQV,hQE,
    hQInc,hEdgeCount,hVertexCount,hEuler,hL,?_⟩
  intro hmean
  let : Q.Finite := hQFinite
  exact f.forwardComponent_native_original_principal_of_free_boundary_means hn hz n
    hΩ hΩk hΩV ha hreg hSourceFinite hR haR A hpoly hAclosed ζ d r hd hr hq
    EremenkosConjecture.complexPlaneHomeomorph F T hLabels hCharts hF hProper hFPair hKAxis
    b hBJ hBDis hBCover.symm Q hQConnected hQV hQE h hh hL hmean
end WanderingDynamics.PlaneMeromorphicMap
