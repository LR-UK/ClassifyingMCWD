module
public import MCWDClassification.MeromorphicGeometricNetworkSourceDual
public import MCWDClassification.AxisProperArcNetworkEuler
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Pointwise in the SAME radius: the entire actual polygonal cut network
has a derived source dual Euler defect. Actual source-frontier charts come
from the already selected good radius, not a supplied combinatorial count.
No radius or cofinal sequence is reselected by this adapter. -/
theorem forwardComponent_polygonal_network_source_dual_euler
    {ι : Type*} [Fintype ι]
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ D ∈ s,TauCeti.IsJordanCurve D)
    (hdis : ∀ D ∈ s,∀ D' ∈ s,D ≠ D' → Disjoint D D')
    (hfront : frontier Ω = ⋃ D ∈ s,D) (a : ℂ)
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
      (∀ x : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,x ∈ e.source) →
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
  obtain ⟨N,hN,hzero,hdata⟩ := f.forwardComponent_geometric_polygonal_network_source_dual
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront a ha A hAΩ p q hpoly harc hinterior havoid hends hApair
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN haR
  dsimp only
  intro hcharts
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨hC,hCc,hK,T,F,hcover,hFk,hlabels,hproper,hFp,hKaxis,_hdual⟩ := hdata R hR hRN haR
  have hCcl : closure C ⊆ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  have hCk : IsCompact (closure C) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hCcl
  obtain ⟨hpieces,Q,hQfin,hQconn,hQV,hQE,hQInc,hQcE,hQcV,hEuler⟩ :=
    MCWDClassification.exists_axis_proper_arc_network_dual_euler H hC hCc hCk hcharts F hFk hproper hFp hKaxis
  exact ⟨hC,hCc,hK,T,F,hcover,hFk,hlabels,hproper,hFp,hKaxis,
    hpieces,Q,hQfin,hQconn,hQV,hQE,hQInc,hQcE,hQcV,hEuler⟩
end WanderingDynamics.PlaneMeromorphicMap
