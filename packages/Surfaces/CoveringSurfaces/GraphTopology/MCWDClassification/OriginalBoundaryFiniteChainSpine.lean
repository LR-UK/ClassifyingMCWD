module
public import MCWDClassification.OriginalBoundaryChainSpineStep
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1800000
namespace MCWDClassification

/-- CONSTRUCT an actual chain through any NONEMPTY selected finite family
of original boundaries, starting at original D. Physical cuts remain
pairwise disjoint and proper polygonal; selected boundary subarcs glue
them into ONE injective spine. The two end boundaries meet that spine only
at its endpoints, and all untouched original boundaries stay untouched.
This derives the geometric input for closing a global Jordan seam. -/
theorem exists_original_boundary_connector_chain_spine
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = C)
    (hdis : ∀ C ∈ s,∀ E ∈ s,C ≠ E → Disjoint C E)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {D : Set Plane} (hD : D ∈ s) (t : Finset (Set Plane)) (hts : t ⊆ s) (hDt : D ∉ t)
    (htne : t.Nonempty) :
    ∃ (T : Finset (Set Plane)) (A : Set Plane) (a b : Plane) (E : Set Plane),
      T.card = t.card ∧
      (∀ P ∈ T,∃ p ∈ frontier Ω,∃ q ∈ frontier Ω,p ≠ q ∧ IsPolygonal P ∧
        IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧ P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω) ∧
      (∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q) ∧
      IsClosed (⋃ P ∈ T,P) ∧ IsConnected (Ω \ ⋃ P ∈ T,P) ∧
      IsArcBetween A a b ∧ (⋃ P ∈ T,P) ⊆ A ∧ A ⊆ (⋃ P ∈ T,P) ∪ frontier Ω ∧
      a ∈ (⋃ P ∈ T,P) ∧ b ∈ (⋃ P ∈ T,P) ∧ A ∩ D = {a} ∧ E ∈ t ∧ A ∩ E = {b} ∧
      (∀ C ∈ t,(A ∩ C).Nonempty) ∧
      (∀ C ∈ s,C ≠ D → C ∉ t → Disjoint A C) ∧ A ⊆ closure Ω := by
  classical
  revert hts hDt htne
  induction t using Finset.induction_on with
  | empty => simp
  | @insert C t hCt ih =>
      intro hts hDt _
      have hCs : C ∈ s := hts (Finset.mem_insert_self C t)
      have hCD : C ≠ D := by
        intro he
        exact hDt (he ▸ Finset.mem_insert_self C t)
      have hCfront : C ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hCs,hz⟩
      have hDfront : D ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hz⟩
      by_cases ht0 : t = ∅
      · subst t
        obtain ⟨J,hJC⟩ := hPoly C hCs
        obtain ⟨b,hb,a,ha,hba,P,hpoly,harc,hin,hmeet,_hPO,hCP,hDP,hcl,hclosed,hconn,_⟩ :=
          exists_next_original_boundary_forest_connector hΩ hΩc hΩk s hJ hdis hfront J
            (hJC.symm ▸ hCs) hD (by simpa only [hJC] using hCD)
            ∅ isClosed_empty (by simp) (by simpa using hΩc) (by simp)
        have hbC : b ∈ C := hJC ▸ hb
        have hCP' : P ∩ C = {b} := by rw [inter_comm]; simpa only [hJC] using hCP
        have hDP' : P ∩ D = {a} := by rw [inter_comm]; exact hDP
        have hConn : IsConnected (Ω \ P) := by simpa using hconn
        have hPother : ∀ E ∈ s,E ≠ D → E ≠ C → Disjoint P E := by
          intro E hEs hED hEC
          apply disjoint_left.mpr
          intro z hzP hzE
          have hzF := hfront.symm ▸ mem_iUnion₂.mpr ⟨E,hEs,hzE⟩
          have he : z ∈ ({b,a} : Set Plane) := hmeet ▸ ⟨hzP,hzF⟩
          rcases mem_insert_iff.mp he with hzb | hza
          · exact disjoint_left.mp (hdis E hEs C hCs hEC) hzE (hzb.symm ▸ hbC)
          · have heq : z = a := mem_singleton_iff.mp hza
            exact disjoint_left.mp (hdis E hEs D hD hED) hzE (heq.symm ▸ ha)
        refine ⟨{P},P,a,b,C,?_,?_,?_,?_,?_,harc.reverse,?_,?_,?_,?_,hDP',?_,hCP',?_,?_,hcl⟩
        · simp
        · intro Q hQ
          have he : Q = P := Finset.mem_singleton.mp hQ
          subst Q
          exact ⟨a,hDfront ha,b,hCfront hbC,hba.symm,hpoly,harc.reverse,
            (fun z hz => (hin (by simpa only [pair_comm] using hz)).1),
            (by simpa only [pair_comm] using hmeet),hcl⟩
        · simp
        · simpa using harc.isArc.isClosed
        · simpa using hConn
        · simp
        · simp
        · simpa using harc.right_mem
        · simpa using harc.left_mem
        · simp
        · intro E hE
          have he : E = C := by simpa using hE
          subst E
          exact ⟨b,harc.left_mem,hbC⟩
        · intro E hEs hED hEt
          exact hPother E hEs hED (fun he => hEt (he ▸ Finset.mem_insert_self C ∅))
      · have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht0
        have hts0 : t ⊆ s := fun E hE => hts (Finset.mem_insert_of_mem hE)
        have hDt0 : D ∉ t := fun h => hDt (Finset.mem_insert_of_mem h)
        obtain ⟨T,A,a,b,E,hcard,hgeom,hpair,hclosed,hconn,hA,hOA,hAO,haO,hbO,hAD,hEt,hAE,
          hTouched,hUntouched,_hAcl⟩ := ih hts0 hDt0 htne
        let O := ⋃ P ∈ T,P
        have hEs : E ∈ s := hts0 hEt
        have hCE : C ≠ E := fun he => hCt (he ▸ hEt)
        have hAC : Disjoint A C := hUntouched C hCs hCD hCt
        obtain ⟨J,hJC⟩ := hPoly C hCs
        obtain ⟨c,hc,d,hd,hcd,P,B,hpoly,harc,hin,hmeet,hPO,_hAP,hB,hBE,hNewArc,hNewC,hNewOA,hNewAO,
          hOther,hNewClosed,hNewConn,hPcl⟩ :=
          exists_next_original_boundary_chain_spine hΩ hΩc hΩk s hJ hdis hfront hclosed hconn hOA hAO
            hA hbO hEs hCs hCE hAE hAC J hJC
        let A' := (A ∪ B) ∪ P
        let T' := insert P T
        have hPnot : P ∉ T := by
          intro hP
          exact disjoint_left.mp hPO harc.left_mem (mem_iUnion₂.mpr ⟨P,hP,harc.left_mem⟩)
        have hUnion : (⋃ Q ∈ T',Q) = O ∪ P := by
          change (⋃ Q ∈ insert P T,Q) = O ∪ P
          rw [Finset.set_biUnion_insert]
          exact union_comm P O
        have hED : E ≠ D := fun he => hDt0 (he ▸ hEt)
        have hRoot : A' ∩ D = {a} := by
          change ((A ∪ B) ∪ P) ∩ D = {a}
          rw [hOther D hD hED.symm hCD.symm,hAD]
        have hSubO (Q : Set Plane) (hQ : Q ∈ T) : Q ⊆ O :=
          fun z hz => mem_iUnion₂.mpr ⟨Q,hQ,hz⟩
        have hOldA : A ⊆ A' := subset_union_left.trans subset_union_left
        have hOcl : O ∪ P ⊆ closure Ω := by
          apply union_subset _ hPcl
          intro z hz
          obtain ⟨Q,hQ,hzQ⟩ := mem_iUnion₂.mp hz
          obtain ⟨p,_,q,_,_,_,_,_,_,hQcl⟩ := hgeom Q hQ
          exact hQcl hzQ
        refine ⟨T',A',a,d,C,?_,?_,?_,?_,?_,hNewArc,?_,?_,?_,?_,hRoot,?_,hNewC,?_,?_,?_⟩
        · change (insert P T).card = (insert C t).card
          rw [Finset.card_insert_of_notMem hPnot,Finset.card_insert_of_notMem hCt,hcard]
        · intro Q hQ
          rcases Finset.mem_insert.mp hQ with he | hQT
          · subst Q
            exact ⟨c,(hfront.symm ▸ mem_iUnion₂.mpr ⟨E,hEs,hc⟩),d,hCfront hd,hcd,hpoly,harc,
              (fun z hz => (hin hz).1),hmeet,hPcl⟩
          · exact hgeom Q hQT
        · intro Q hQ R hR hQR
          by_cases hQP : Q = P
          · have hRP : R ≠ P := fun he => hQR (hQP.trans he.symm)
            have hRT := (Finset.mem_insert.mp hR).resolve_left hRP
            rw [hQP]
            exact hPO.mono_right (hSubO R hRT)
          · have hQT := (Finset.mem_insert.mp hQ).resolve_left hQP
            by_cases hRP : R = P
            · rw [hRP]
              exact (hPO.mono_right (hSubO Q hQT)).symm
            · exact hpair Q hQT R ((Finset.mem_insert.mp hR).resolve_left hRP) hQR
        · rw [hUnion]
          exact hNewClosed
        · rw [hUnion]
          exact hNewConn
        · rw [hUnion]
          exact hNewOA
        · rw [hUnion]
          exact hNewAO
        · rw [hUnion]
          exact Or.inl haO
        · rw [hUnion]
          exact Or.inr harc.right_mem
        · exact Finset.mem_insert_self C t
        · intro Q hQ
          rcases Finset.mem_insert.mp hQ with he | hQt
          · subst Q
            exact ⟨d,harc.right_mem |> Or.inr,hd⟩
          · exact (hTouched Q hQt).mono (fun z hz => ⟨hOldA hz.1,hz.2⟩)
        · intro Q hQs hQD hQt
          have hQC : Q ≠ C := fun he => hQt (he ▸ Finset.mem_insert_self C t)
          have hQold : Q ∉ t := fun h => hQt (Finset.mem_insert_of_mem h)
          have hQE : Q ≠ E := fun he => hQold (he ▸ hEt)
          rw [disjoint_iff_inter_eq_empty]
          change ((A ∪ B) ∪ P) ∩ Q = ∅
          rw [hOther Q hQs hQE hQC]
          exact disjoint_iff_inter_eq_empty.mp (hUntouched Q hQs hQD hQold)
        · exact hNewAO.trans (union_subset hOcl frontier_subset_closure)

end MCWDClassification
