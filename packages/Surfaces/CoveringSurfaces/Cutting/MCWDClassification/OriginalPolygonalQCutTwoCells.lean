module
public import MCWDClassification.OriginalBoundarySimplyConnectedForest
public import MCWDClassification.ClosedObstacleSameBoundaryCrosscutSelection
public import MCWDClassification.OriginalOuterBoundaryCrosscutTwoComponents
public import MCWDClassification.PlaneBarrierComponentSimpleConnectivity
@[expose] public section
noncomputable section
open Set Function Schoenflies Bornology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1200000
namespace MCWDClassification

/-- CONSTRUCT q actual pairwise-disjoint proper polygonal cuts of the
original bounded q-bordered target, and prove that their complement has
EXACTLY TWO actual simply connected components. The q-1 forest, the last
cut, all endpoint incidences, cardinality and cell topology are DERIVED.
No cut-system/PL/Euler/slit-Jordan premise. Critical-value avoidance is a
SEPARATE geometric selection step and is not claimed by this theorem. -/
theorem exists_original_polygonal_q_cuts_two_simply_connected_components
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = C)
    (hdis : ∀ C ∈ s,∀ E ∈ s,C ≠ E → Disjoint C E)
    (hfront : frontier Ω = ⋃ C ∈ s,C) :
    ∃ T : Finset (Set Plane),T.card = s.card ∧
      (∀ P ∈ T,∃ p ∈ frontier Ω,∃ q ∈ frontier Ω,p ≠ q ∧
        IsPolygonal P ∧ IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧
        P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω) ∧
      (∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q) ∧
      IsClosed (⋃ P ∈ T,P) ∧
      ∃ l ∈ Ω \ ⋃ P ∈ T,P,∃ r ∈ Ω \ ⋃ P ∈ T,P,
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) l ≠ connectedComponentIn (Ω \ ⋃ P ∈ T,P) r ∧
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) '' (Ω \ ⋃ P ∈ T,P) =
          {connectedComponentIn (Ω \ ⋃ P ∈ T,P) l,connectedComponentIn (Ω \ ⋃ P ∈ T,P) r} ∧
        ∀ x ∈ Ω \ ⋃ P ∈ T,P,IsSimplyConnected (connectedComponentIn (Ω \ ⋃ P ∈ T,P) x) := by
  classical
  obtain ⟨D,hD,F,T,hT,hcard,hΩD,hgeom,hpair,hclosed,hconn,_hsim,hcomp,hunb,hroot⟩ :=
    exists_original_boundary_simply_connected_connector_forest hΩ hΩc hΩk s hJ hPoly hdis hfront
  let O := ⋃ P ∈ T,P
  have hDF : D ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hz⟩
  obtain ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hPO,_hDP,hclosure,_⟩ :=
    exists_polygonal_crosscut_on_original_boundary_off_obstacle hΩ hΩk s hJ hdis hfront
      O hclosed hconn hD hroot
  have hPnot : P ∉ T := by
    intro hPT
    have hpO : p ∈ O := mem_iUnion₂.mpr ⟨P,hPT,harc.left_mem⟩
    exact disjoint_left.mp hPO harc.left_mem hpO
  let T' := insert P T
  have hUnion : (⋃ Q ∈ T',Q) = O ∪ P := by
    ext z
    simp only [T',O,mem_iUnion,Finset.mem_insert,mem_union]
    aesop
  have hclosed' : IsClosed (⋃ Q ∈ T',Q) := by
    rw [hUnion]
    exact hclosed.union harc.isArc.isClosed
  have hSet : (Ω \ ⋃ Q ∈ T',Q) = (Ω \ O) \ P := by
    rw [hUnion]
    ext z
    simp only [Set.mem_sdiff,mem_union,not_or,and_assoc]
  have hW : IsOpen (Ω \ O) := hΩ.sdiff hclosed
  obtain ⟨l,hl,r,hr,hne,hcover⟩ := original_outer_boundary_crosscut_exactly_two_components
    hW hconn (hJ D hD) (sdiff_subset.trans hΩD) hp hq hpq harc hpoly hinside
  have htotal : IsConnected ((Ωᶜ ∪ O) ∪ P) := by
    apply hcomp.union _ harc.isArc.isConnected
    refine ⟨p,Or.inl ?_,harc.left_mem⟩
    exact fun h => (hDF hp).2 (hΩ.interior_eq.symm ▸ h)
  have htotalclosed : IsClosed ((Ωᶜ ∪ O) ∪ P) :=
    (hΩ.isClosed_compl.union hclosed).union harc.isArc.isClosed
  have htotalunb : ¬ IsBounded ((Ωᶜ ∪ O) ∪ P) :=
    fun h => hunb (h.subset subset_union_left)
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
  refine ⟨T',?_,?_,?_,hclosed',?_⟩
  · change (insert P T).card = s.card
    rw [Finset.card_insert_of_notMem hPnot]
    exact hcard
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with hQP | hQT
    · subst Q
      exact ⟨p,hDF hp,q,hDF hq,hpq,hpoly,harc,(fun z hz => (hinside hz).1),hmeet,hclosure⟩
    · obtain ⟨C,hC,hCQ⟩ := Finset.mem_image.mp (hT ▸ hQT)
      obtain ⟨a,ha,b,hb,hab,hpol,hac,hin,hme,hCA,hDA,hcl⟩ := hgeom C hC
      rw [←hCQ]
      refine ⟨a,?_,b,hDF hb,hab,hpol,hac,hin,hme,hcl⟩
      rw [hfront]
      exact mem_iUnion₂.mpr ⟨C,Finset.mem_of_mem_erase hC,ha⟩
  · intro Q hQ R hR hQR
    by_cases hQP : Q = P
    · have hRP : R ≠ P := fun he => hQR (hQP.trans he.symm)
      have hRT : R ∈ T := (Finset.mem_insert.mp hR).resolve_left hRP
      rw [hQP]
      exact hPO.mono_right (fun (z : Plane) (hz : z ∈ R) => (show z ∈ O from mem_iUnion₂.mpr ⟨R,hRT,hz⟩))
    · have hQT : Q ∈ T := (Finset.mem_insert.mp hQ).resolve_left hQP
      by_cases hRP : R = P
      · rw [hRP]
        exact (hPO.mono_right (fun (z : Plane) (hz : z ∈ Q) => (show z ∈ O from mem_iUnion₂.mpr ⟨Q,hQT,hz⟩))).symm
      · have hRT : R ∈ T := (Finset.mem_insert.mp hR).resolve_left hRP
        exact hpair Q hQT R hRT hQR
  · rw [hSet]
    exact ⟨l,hl,r,hr,hne,hcover,hsimcomp⟩

end MCWDClassification

