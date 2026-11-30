module
public import MCWDClassification.MeromorphicNonproperQExhaustionBothCellTraces
public import MCWDClassification.MeromorphicLargeRadiusPrincipalExhaustion
public import MCWDClassification.MeromorphicNonproperFiniteConnectivityInfiniteArea

@[expose] public section
noncomputable section
open Set Function Filter MeasureTheory Metric Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Explicit pending target-stage principal estimate. The antecedent is only
ordinary actual strong two-cell q-target geometry, exactly as constructed by
`forwardComponent_nonproper_q_exhaustion_both_cell_traces`. No exhaustion,
source-area bound or connectivity conclusion is an input. This definition is
not a proved assertion of the remaining Ahlfors estimate. -/
def ForwardStrongQTargetPrincipalEstimate (f : PlaneMeromorphicMap)
    (z : ℂ) (n : ℕ) (a : ℂ) : Prop :=
  let U := (f.forwardComponent z n : Set ℂ)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  ∀ Ω : Set ℂ,
    IsOpen Ω → IsConnected Ω → IsCompact (closure Ω) →
    closure Ω ⊆ (f.forwardComponent z (n+1) : Set ℂ) →
    f.representative a ∈ Ω →
    (
        ∃ (s : Finset (Set ℂ)) (T : Finset (Set Plane)) (A : T → Set ℂ) (p q : T → ℂ),
          (∀ C ∈ s,TauCeti.IsJordanCurve C) ∧
          (∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = H '' C) ∧
          (∀ C ∈ s,∀ C' ∈ s,C ≠ C' → Disjoint C C') ∧ frontier Ω = ⋃ C ∈ s,C ∧
          3 ≤ s.card ∧ T.card = s.card ∧ (∀ i,H '' A i = i.val) ∧
          (∀ i,A i ⊆ closure Ω) ∧
          (∀ i,IsPolygonal (H '' A i)) ∧
          (∀ i,IsArcBetween (H '' A i) (H (p i)) (H (q i))) ∧
          (∀ i,p i ≠ q i ∧ p i ∈ frontier Ω ∧ q i ∈ frontier Ω) ∧
          (∀ i,A i \ {p i,q i} ⊆ Ω) ∧
          (∀ i,A i ∩ frontier Ω = {p i,q i}) ∧
          Pairwise (Disjoint on A) ∧ Disjoint (frontier Ω ∪ ⋃ i,A i)
            (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)) ∧
          (∀ x ∈ MCWDClassification.sphereComplement Ω,∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
            y ∈ connectedComponentIn (MCWDClassification.sphereComplement Ω) x) ∧
          ∃ l ∈ Ω \ ⋃ i,A i,∃ r ∈ Ω \ ⋃ i,A i,
            connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) r ∧
            connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) =
              {connectedComponentIn (Ω \ ⋃ i,A i) l,connectedComponentIn (Ω \ ⋃ i,A i) r} ∧
            (∀ x ∈ Ω \ ⋃ i,A i,IsSimplyConnected (connectedComponentIn (Ω \ ⋃ i,A i) x)) ∧
            ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
              frontier (connectedComponentIn (Ω \ ⋃ i,A i) r)
    ) →
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let σ := fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)
    let W := U ∩ f.representative ⁻¹' Ω
    let cuts := fun R => connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let L := fun R : ℝ => TauCeti.circleLIntegral ((frontier (cuts R) ∩ W).indicator ρ) 0 R
    ∃ (h : ℝ) (N : Set ℝ),volume N = 0 ∧
      ∀ R,0 < R → R ∉ N → ‖a‖ < R → L R < ∞ →
        (∫ w in cuts R,δ w^2) ≤
          12*(∫⁻ w in Ω,σ w).toReal*(sphereConnectivity U).toNat+h*(L R).toReal

/-- Actual strong-q exhaustion discharges every exhaustion/seed obligation
in the existing area consumer. Only the explicitly named target-stage estimate
remains a parameter. -/
theorem forwardComponent_finite_area_of_strong_q_target_principal
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ))
    (hthree : 3 ≤ sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ))
    (hprincipal : f.ForwardStrongQTargetPrincipalEstimate z n a) :
    (∫⁻ w in (f.forwardComponent z n : Set ℂ),ENNReal.ofReal
      ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w)^2)) < ∞ := by
  obtain ⟨Ω,hΩm,_hΩunion,hΩdata,_hnest,_hGm,hGunion,_⟩ :=
    f.forwardComponent_nonproper_q_exhaustion_both_cell_traces hn hz n ha hthree
  have hbound := f.forwardComponent_area_bound_of_large_radius_principal_exhaustion
    hn hz n ha Ω hΩm (fun k => (hΩdata k).1) (fun k => (hΩdata k).2.2.1)
    (fun k => (hΩdata k).2.2.2.1) (fun k => (hΩdata k).2.2.2.2.1) hGunion
    ((sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ) (by positivity)
  apply (hbound ?_).2
  intro k
  obtain ⟨ho,hc,hk,hV,haΩ,hQ⟩ := hΩdata k
  exact hprincipal (Ω k) ho hc hk hV haΩ hQ

/-- The checked infinite-area theorem contradicts the actual strong-q
exhaustion area bound. The remaining local Ahlfors estimate is explicit. -/
theorem forwardComponent_nonproper_finite_connectivity_false_of_strong_q_principal
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ))
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (hfinite : sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    (hthree : 3 ≤ sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ))
    (hprincipal : f.ForwardStrongQTargetPrincipalEstimate z n a) : False := by
  have hfin := f.forwardComponent_finite_area_of_strong_q_target_principal hn hz n ha hthree hprincipal
  rw [f.nonproper_transcendental_finite_connectivity_spherical_area_eq_top
    hn htrans hz n hnp hfinite hthree] at hfin
  exact (lt_irrefl _ hfin)

/-- All source seeds, target stages and limiting arguments are constructed
internally. Supplying the ordinary target-stage estimate finishes precisely
the nonproper connectivity branch; it is not supplied by this theorem. -/
theorem forwardComponent_connectivity_eq_top_of_strong_q_target_principal
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (hthree : 3 ≤ sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ))
    (hprincipal : sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤ →
      ∀ a ∈ (f.forwardComponent z n : Set ℂ),
        f.ForwardStrongQTargetPrincipalEstimate z n a) :
    sphereConnectivity (f.forwardComponent z n : Set ℂ) = ⊤ := by
  by_contra hne
  have hfinite := lt_top_iff_ne_top.mpr hne
  obtain ⟨a,ha⟩ := (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz n)).nonempty
  exact f.forwardComponent_nonproper_finite_connectivity_false_of_strong_q_principal
    hn htrans hz n ha hnp hfinite hthree (hprincipal hfinite a ha)

end WanderingDynamics.PlaneMeromorphicMap
