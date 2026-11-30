module
public import MCWDClassification.OriginalBoundaryFiniteChainSpine
public import MCWDClassification.OriginalBoundaryChainSeamClosure
public import MCWDClassification.OriginalBoundarySpineComplement
public import MCWDClassification.JordanSeamActualTargetSides
public import MCWDClassification.PlaneBarrierComponentSimpleConnectivity
@[expose] public section
noncomputable section
open Set Function Schoenflies Bornology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 2000000
namespace MCWDClassification

/-- CONSTRUCT the stronger Ahlfors target system for at least two original
boundary components. ALL q disjoint proper polygonal cuts lie on ONE
constructed Jordan seam. Its two actual complementary target cells are
simply connected, and EVERY cut supplies its whole boundary trace to BOTH
cells. All incidence, cardinality and cell topology are conclusions. -/
theorem exists_original_polygonal_q_cuts_both_cell_traces
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = C)
    (hdis : ∀ C ∈ s,∀ E ∈ s,C ≠ E → Disjoint C E)
    (hfront : frontier Ω = ⋃ C ∈ s,C) (hq : 2 ≤ s.card) :
    ∃ (T : Finset (Set Plane)) (J : Set Plane),T.card = s.card ∧
      (∀ P ∈ T,∃ p ∈ frontier Ω,∃ q ∈ frontier Ω,p ≠ q ∧
        IsPolygonal P ∧ IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧
        P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω) ∧
      (∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q) ∧
      IsClosed (⋃ P ∈ T,P) ∧ TauCeti.IsJordanCurve J ∧
      (⋃ P ∈ T,P) ⊆ J ∧ J ⊆ (⋃ P ∈ T,P) ∪ frontier Ω ∧
      ∃ l ∈ Ω \ ⋃ P ∈ T,P,∃ r ∈ Ω \ ⋃ P ∈ T,P,
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) l = Ω ∩ inside J ∧
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) r = Ω ∩ outside J ∧
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) l ≠ connectedComponentIn (Ω \ ⋃ P ∈ T,P) r ∧
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) '' (Ω \ ⋃ P ∈ T,P) =
          {connectedComponentIn (Ω \ ⋃ P ∈ T,P) l,connectedComponentIn (Ω \ ⋃ P ∈ T,P) r} ∧
        (∀ x ∈ Ω \ ⋃ P ∈ T,P,IsSimplyConnected (connectedComponentIn (Ω \ ⋃ P ∈ T,P) x)) ∧
        (∀ P ∈ T,P ⊆ frontier (connectedComponentIn (Ω \ ⋃ P ∈ T,P) l) ∩
          frontier (connectedComponentIn (Ω \ ⋃ P ∈ T,P) r)) := by
  classical
  obtain ⟨D,hD,t,hts,hDt,_hst,_,_,hcell,_,_,hscard⟩ :=
    exists_bounded_jordan_domain_decomposition hΩ hΩc hΩk s hJ hdis hfront
  have htne : t.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp only [he,Finset.card_empty] at hscard
    omega
  obtain ⟨T,A,a,b,E,hcard,hgeom,hpair,hclosed,hconn,hA,hOA,hAO,haO,hbO,hAD,hEt,hAE,
    hTouch,_hUntouch,_hAcl⟩ :=
    exists_original_boundary_connector_chain_spine hΩ hΩc hΩk s hJ hPoly hdis hfront hD t hts hDt htne
  let O := ⋃ P ∈ T,P
  have hED : E ≠ D := fun he => hDt (he ▸ hEt)
  obtain ⟨c,hc,d,hd,hcd,P,J,hpoly,hP,hin,hmeet,hPO,hPcl,hSeam,hOPJ,hJOP,_hRestrict⟩ :=
    exists_original_boundary_chain_jordan_seam_closure hΩ hΩk s hJ hdis hfront
      hclosed hconn hOA hAO hA haO hbO (hts hEt) hD hED hAE hAD
  have hPnot : P ∉ T := by
    intro hPT
    exact disjoint_left.mp hPO hP.left_mem (mem_iUnion₂.mpr ⟨P,hPT,hP.left_mem⟩)
  let T' := insert P T
  have hUnion : (⋃ Q ∈ T',Q) = O ∪ P := by
    change (⋃ Q ∈ insert P T,Q) = O ∪ P
    rw [Finset.set_biUnion_insert]
    exact union_comm P O
  have hSet : (Ω \ ⋃ Q ∈ T',Q) = (Ω \ O) \ P := by
    rw [hUnion]
    ext z
    simp only [Set.mem_sdiff,mem_union,not_or,and_assoc]
  have hfrontNot : frontier Ω ⊆ Ωᶜ := by
    intro z hz hzΩ
    exact hz.2 (hΩ.interior_eq.symm ▸ hzΩ)
  have hCF : E ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨E,hts hEt,hz⟩
  have hDF : D ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hz⟩
  have hComp := original_boundary_spine_complement_connected_unbounded
    (hJ D hD) t (fun C hCt => hJ C (hts hCt)) hcell hA
    ((show a ∈ A ∩ D from hAD.symm ▸ mem_singleton a).2) hTouch hOA
    (hAO.trans (union_subset subset_union_left (hfrontNot.trans subset_union_right)))
  have hWJ : (Ω \ O) ∩ J = (Ω \ O) ∩ P := by
    apply Subset.antisymm
    · intro z hz
      rcases hJOP hz.2 with hzOP | hzF
      · exact ⟨hz.1,hzOP.resolve_left hz.1.2⟩
      · exact False.elim (hfrontNot hzF hz.1.1)
    · exact fun z hz => ⟨hz.1,hOPJ (Or.inr hz.2)⟩
  obtain ⟨l,hl,r,hr,hLI,hRO,hne,hcover⟩ := jordan_seam_closing_cut_actual_two_sides
    (hΩ.sdiff hclosed) hconn hSeam hP hpoly
    (fun h => hfrontNot (hCF hc) h.1) (fun h => hfrontNot (hDF hd) h.1) hin hWJ
  have hIn : (Ω \ O) ∩ inside J = Ω ∩ inside J := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨hz.1.1,hz.2⟩
    intro z hz
    exact ⟨⟨hz.1,(fun hzO => hz.2.1 (hOPJ (Or.inl hzO)))⟩,hz.2⟩
  have hOut : (Ω \ O) ∩ outside J = Ω ∩ outside J := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨hz.1.1,hz.2⟩
    intro z hz
    exact ⟨⟨hz.1,(fun hzO => hz.2.1 (hOPJ (Or.inl hzO)))⟩,hz.2⟩
  rw [hIn] at hLI
  rw [hOut] at hRO
  have htotal : IsConnected ((Ωᶜ ∪ O) ∪ P) := by
    exact hComp.1.union ⟨c,Or.inl (hfrontNot (hCF hc)),hP.left_mem⟩ hP.isArc.isConnected
  have htotalclosed : IsClosed ((Ωᶜ ∪ O) ∪ P) :=
    (hΩ.isClosed_compl.union hclosed).union hP.isArc.isClosed
  have htotalunb : ¬ IsBounded ((Ωᶜ ∪ O) ∪ P) :=
    fun h => hComp.2 (h.subset subset_union_left)
  have htotalcomp : ((Ωᶜ ∪ O) ∪ P)ᶜ = (Ω \ O) \ P := by
    ext z
    simp only [mem_compl_iff,mem_union,Set.mem_sdiff,not_or,not_not,and_assoc]
  have hsimcomp : ∀ x ∈ (Ω \ O) \ P,IsSimplyConnected (connectedComponentIn ((Ω \ O) \ P) x) := by
    intro x hx
    have hxTotal : x ∉ (Ωᶜ ∪ O) ∪ P := by
      have hh : x ∈ ((Ωᶜ ∪ O) ∪ P)ᶜ := htotalcomp.symm ▸ hx
      exact hh
    have hh := plane_component_compl_closed_connected_unbounded_simply_connected
      htotalclosed htotal.isPreconnected htotalunb hxTotal
    rwa [htotalcomp] at hh
  have hGeom' : ∀ Q ∈ T',∃ p ∈ frontier Ω,∃ q ∈ frontier Ω,p ≠ q ∧
      IsPolygonal Q ∧ IsArcBetween Q p q ∧ Q \ {p,q} ⊆ Ω ∧
      Q ∩ frontier Ω = {p,q} ∧ Q ⊆ closure Ω := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with he | hQT
    · subst Q
      exact ⟨c,hCF hc,d,hDF hd,hcd,hpoly,hP,(fun z hz => (hin hz).1),hmeet,hPcl⟩
    · exact hgeom Q hQT
  have hTrace : ∀ Q ∈ T',Q ⊆ frontier ((Ω \ O) ∩ inside J) ∩ frontier ((Ω \ O) ∩ outside J) := by
    rw [hIn,hOut]
    apply jordan_seam_cut_family_frontier_traces hΩ hSeam T'
    · intro Q hQ
      obtain ⟨p,_,q,_,_,_,ha,hint,_⟩ := hGeom' Q hQ
      exact ⟨p,q,ha,hint⟩
    · intro Q hQ z hz
      apply hOPJ
      rw [←hUnion]
      exact mem_iUnion₂.mpr ⟨Q,hQ,hz⟩
  refine ⟨T',J,?_,hGeom',?_,?_,hSeam,?_,?_,?_⟩
  · change (insert P T).card = s.card
    rw [Finset.card_insert_of_notMem hPnot,hcard,hscard]
  · intro Q hQ R hR hQR
    by_cases hQP : Q = P
    · have hRP : R ≠ P := fun he => hQR (hQP.trans he.symm)
      have hRT := (Finset.mem_insert.mp hR).resolve_left hRP
      rw [hQP]
      exact hPO.mono_right (fun (z : Plane) (hz : z ∈ R) => (show z ∈ O from mem_iUnion₂.mpr ⟨R,hRT,hz⟩))
    · have hQT := (Finset.mem_insert.mp hQ).resolve_left hQP
      by_cases hRP : R = P
      · rw [hRP]
        exact (hPO.mono_right (fun (z : Plane) (hz : z ∈ Q) => (show z ∈ O from mem_iUnion₂.mpr ⟨Q,hQT,hz⟩))).symm
      · exact hpair Q hQT R ((Finset.mem_insert.mp hR).resolve_left hRP) hQR
  · rw [hUnion]
    exact hclosed.union hP.isArc.isClosed
  · rwa [hUnion]
  · rwa [hUnion]
  · rw [hSet]
    refine ⟨l,hl,r,hr,hLI,hRO,hne,hcover,hsimcomp,?_⟩
    intro Q hQ
    rw [hLI,hRO]
    rw [←hIn,←hOut]
    exact hTrace Q hQ

end MCWDClassification
