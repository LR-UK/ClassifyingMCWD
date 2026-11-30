module
public import MCWDClassification.ComplexIndexedRegularQTargetBothCellTraces
public import MCWDClassification.ComplexIndexedPolygonalQExhaustion
public import MCWDClassification.RegularExhaustionConnectivityLimit
public import MCWDClassification.JordanDomainConnectivityEuler
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
open scoped Topology
set_option maxHeartbeats 2000000
namespace MCWDClassification

/-- A compact-neighbourhood oracle for the stronger Ahlfors target. The
ambient connectivity threshold is transferred through an ACTUAL regular
open exhaustion and the Jordan boundary count, then a sufficiently late
stage containing the given compact seed is chosen. No initial boundary
count or target-cut/incidence premise is supplied. -/
theorem exists_compact_seed_regular_q_target_both_cell_traces
    {K G N : Set ℂ} (hK : IsCompact K) (hG : IsOpen G) (hGc : IsConnected G)
    (hKG : K ⊆ G) (hN : N.Countable) (hthree : 3 ≤ sphereConnectivity G) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    ∃ (Ω : Set ℂ) (s : Finset (Set ℂ)) (T : Finset (Set Plane))
      (A : T → Set ℂ) (p q : T → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ K ⊆ Ω ∧ closure Ω ⊆ G ∧
      (∀ C ∈ s,TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = H '' C) ∧
      (∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D) ∧ frontier Ω = ⋃ C ∈ s,C ∧
      3 ≤ s.card ∧ T.card = s.card ∧ (∀ i,H '' A i = i.val) ∧
      (∀ i,A i ⊆ closure Ω) ∧
      (∀ i,IsPolygonal (H '' A i)) ∧
      (∀ i,IsArcBetween (H '' A i) (H (p i)) (H (q i))) ∧
      (∀ i,p i ≠ q i ∧ p i ∈ frontier Ω ∧ q i ∈ frontier Ω) ∧
      (∀ i,A i \ {p i,q i} ⊆ Ω) ∧
      (∀ i,A i ∩ frontier Ω = {p i,q i}) ∧
      Pairwise (Disjoint on A) ∧ Disjoint (frontier Ω ∪ ⋃ i,A i) N ∧
      (∀ x ∈ sphereComplement Ω,∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement Ω) x) ∧
      ∃ l ∈ Ω \ ⋃ i,A i,∃ r ∈ Ω \ ⋃ i,A i,
        connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) r ∧
        connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) =
          {connectedComponentIn (Ω \ ⋃ i,A i) l,connectedComponentIn (Ω \ ⋃ i,A i) r} ∧
        (∀ x ∈ Ω \ ⋃ i,A i,IsSimplyConnected (connectedComponentIn (Ω \ ⋃ i,A i) x)) ∧
        ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
          frontier (connectedComponentIn (Ω \ ⋃ i,A i) r) := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨V,hVm,hVU,hVdata,_hnest,hVcofinal⟩ :=
    exists_complex_indexed_regular_polygonal_q_exhaustion hG hGc hN
      (fun _ => ∅) (fun _ => isCompact_empty) (fun _ => empty_subset G)
  have hregs (k : ℕ) : ∀ x ∈ sphereComplement (V k),∃ y ∈ sphereComplement G,
      y ∈ connectedComponentIn (sphereComplement (V k)) x := by
    obtain ⟨s,T,A,p,q,_hJ,_hpoly,_hd,_hF,_hcard,_hphys,_hcl,_hpol,_harc,_hends,_hin,_hmeet,
      _hpair,_havoid,hreg,_hcells⟩ := (hVdata k).2.2.2.2.2
    exact hreg
  have hevent : ∀ᶠ k in atTop,3 ≤ sphereConnectivity (V k) :=
    regular_open_exhaustion_eventually_connectivity_ge
      (fun k => (hVdata k).1) hVm hVU hregs 2 hthree
  obtain ⟨k,hk⟩ := hVcofinal K hK hKG
  obtain ⟨j,hj⟩ := eventually_atTop.mp hevent
  let m := max k j
  have hKV : K ⊆ V m := hk.trans (hVm (le_max_left k j))
  have hthreeV : 3 ≤ sphereConnectivity (V m) := hj m (le_max_right k j)
  obtain ⟨ho,hc,hcl,hVG,_hB,s₀,T₀,A₀,p₀,q₀,hJ,hpoly,hd,hF,_hcard,_hphys,_hAcl,_hApol,
    _hAarc,_hends,_hin,_hmeet,_hpair,_havoid,hreg,_hcells⟩ := hVdata m
  have hcard : sphereConnectivity (V m) = (s₀.card : ℕ∞) :=
    sphereConnectivity_jordan_domain_eq_boundary_card ho hc hcl s₀ hJ hd hF
  have hs3 : 3 ≤ s₀.card := by
    rw [hcard] at hthreeV
    exact_mod_cast hthreeV
  obtain ⟨D,s,T,A,p,q,hDo,hDc,hDk,hKD,hDG,hJs,hPolys,hds,hFs,hcardOrig,hrest⟩ :=
    exists_complex_indexed_regular_q_target_both_cell_traces ho hc hcl hG hVG hK hKV
      s₀ hJ hpoly hd hF (by omega) hreg hN
  refine ⟨D,s,T,A,p,q,hDo,hDc,hDk,hKD,hDG,hJs,hPolys,hds,hFs,?_,hrest⟩
  rw [hcardOrig]
  exact hs3

end MCWDClassification
