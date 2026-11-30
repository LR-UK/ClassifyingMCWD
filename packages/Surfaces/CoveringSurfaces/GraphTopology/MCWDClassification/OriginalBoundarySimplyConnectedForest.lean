module
public import MCWDClassification.OriginalBoundaryForestComplement
@[expose] public section
noncomputable section
open Set Function Schoenflies Bornology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification

/-- Select the ACTUAL outer original boundary and construct q-1 disjoint
original-labelled polygonal connectors. The SAME slit domain is proved
simply connected by its derived connected unbounded complement. Its slit
closure is never asserted Jordan and no target system is an input. -/
theorem exists_original_boundary_simply_connected_connector_forest
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = C)
    (hdis : ∀ C ∈ s,∀ E ∈ s,C ≠ E → Disjoint C E)
    (hfront : frontier Ω = ⋃ C ∈ s,C) :
    ∃ D ∈ s,∃ (F : Set Plane → Set Plane) (T : Finset (Set Plane)),
      T = (s.erase D).image F ∧ T.card + 1 = s.card ∧ Ω ⊆ inside D ∧
      (∀ C ∈ s.erase D,∃ p ∈ C,∃ q ∈ D,p ≠ q ∧ IsPolygonal (F C) ∧ IsArcBetween (F C) p q ∧
        F C \ {p,q} ⊆ Ω ∧ F C ∩ frontier Ω = {p,q} ∧
        C ∩ F C = {p} ∧ D ∩ F C = {q} ∧ F C ⊆ closure Ω) ∧
      (∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q) ∧
      IsClosed (⋃ P ∈ T,P) ∧ IsConnected (Ω \ ⋃ P ∈ T,P) ∧
      IsSimplyConnected (Ω \ ⋃ P ∈ T,P) ∧
      IsConnected (Ωᶜ ∪ ⋃ P ∈ T,P) ∧ ¬ IsBounded (Ωᶜ ∪ ⋃ P ∈ T,P) ∧
      (D ∩ ⋃ P ∈ T,P).Finite := by
  classical
  obtain ⟨D,hD,t,_,hDt,hst,_,_,hcell,_⟩ :=
    exists_bounded_jordan_domain_decomposition hΩ hΩc hΩk s hJ hdis hfront
  have htErase : s.erase D = t := by simp only [hst,Finset.erase_insert hDt]
  rw [←htErase] at hcell
  obtain ⟨F,T,hT,hcard,_hInj,hgeom,hpair,hclosed,hconn,hroot,hUnion⟩ :=
    exists_full_original_boundary_connector_forest hΩ hΩc hΩk s hJ hPoly hdis hfront hD
  have hF : ∀ C ∈ s.erase D,∃ p ∈ C,∃ q ∈ D,IsArcBetween (F C) p q := by
    intro C hC
    obtain ⟨p,hp,q,hq,_,_,ha,_⟩ := hgeom C hC
    exact ⟨p,hp,q,hq,ha⟩
  obtain ⟨hcomp,hunb⟩ := original_boundary_connector_forest_complement_connected_unbounded
    (hJ D hD) (s.erase D) (fun C hC => hJ C (Finset.mem_of_mem_erase hC)) hcell F hF
  rw [←hUnion] at hcomp hunb
  have hsim : IsSimplyConnected (Ω \ ⋃ P ∈ T,P) := by
    apply plane_simply_connected_of_open_connected_unbounded_complement
      (hΩ.sdiff hclosed) hconn
    · simpa only [Set.compl_sdiff,union_comm] using hcomp.isPreconnected
    · simpa only [Set.compl_sdiff,union_comm] using hunb
  exact ⟨D,hD,F,T,hT,hcard,(fun z hz => (hcell ▸ hz).1),hgeom,hpair,hclosed,hconn,hsim,
    hcomp,hunb,hroot⟩

end MCWDClassification

