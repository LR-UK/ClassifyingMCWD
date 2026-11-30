module
public import MCWDClassification.OriginalBoundaryForestConnectorStep
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1200000
namespace MCWDClassification

/-- CONSTRUCT an actual pairwise-disjoint connector forest for ANY finite
subfamily of the ORIGINAL polygonal Jordan boundaries, rooted at D.
Every processed boundary has its own original-labelled proper polygonal
arc to D, with exact endpoint incidence. The remaining domain is connected,
root endpoint hits remain finite, and untouched original boundaries remain
untouched. No cut family, accessibility, cardinal or nonseparation premise. -/
theorem exists_partial_original_boundary_connector_forest
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = C)
    (hdis : ∀ C ∈ s,∀ E ∈ s,C ≠ E → Disjoint C E)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {D : Set Plane} (hD : D ∈ s) (t : Finset (Set Plane)) (hts : t ⊆ s) (hDt : D ∉ t) :
    ∃ F : Set Plane → Set Plane,
      (∀ C ∈ t,∃ p ∈ C,∃ q ∈ D,p ≠ q ∧ IsPolygonal (F C) ∧ IsArcBetween (F C) p q ∧
        F C \ {p,q} ⊆ Ω ∧ F C ∩ frontier Ω = {p,q} ∧
        C ∩ F C = {p} ∧ D ∩ F C = {q} ∧ F C ⊆ closure Ω) ∧
      (∀ C ∈ t,∀ E ∈ t,C ≠ E → Disjoint (F C) (F E)) ∧
      IsConnected (Ω \ ⋃ C ∈ t,F C) ∧ (D ∩ ⋃ C ∈ t,F C).Finite ∧
      ∀ E ∈ s,E ∉ t → E ≠ D → Disjoint (⋃ C ∈ t,F C) E := by
  classical
  revert hts hDt
  induction t using Finset.induction_on with
  | empty =>
      intro _ _
      refine ⟨fun _ => ∅,?_,?_,?_,?_,?_⟩
      · simp
      · simp
      · simpa using hΩc
      · simp
      · simp
  | @insert C t hCt ih =>
      intro hts hDt
      have hts0 : t ⊆ s := fun E hE => hts (Finset.mem_insert_of_mem hE)
      have hDt0 : D ∉ t := fun h => hDt (Finset.mem_insert_of_mem h)
      have hCs : C ∈ s := hts (Finset.mem_insert_self C t)
      have hCD : C ≠ D := by
        intro h
        exact hDt (h ▸ Finset.mem_insert_self C t)
      obtain ⟨F,hgeom,hpair,hconnected,hroot,huntouched⟩ := ih hts0 hDt0
      let O := ⋃ E ∈ t,F E
      have hO : IsClosed O := isClosed_biUnion_finset (fun E hE => by
        obtain ⟨p,_,q,_,_,_,ha,_⟩ := hgeom E hE
        exact ha.isArc.isClosed)
      have hOC : Disjoint O C := huntouched C hCs hCt hCD
      obtain ⟨J,hJC⟩ := hPoly C hCs
      have hCJ : J.carrier ∈ s := hJC.symm ▸ hCs
      have hJD : J.carrier ≠ D := by simpa only [hJC] using hCD
      have hOJ : Disjoint O J.carrier := by simpa only [hJC] using hOC
      obtain ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hPO,hCP,hDP,hclosure,
        _hclosed,hnewconn,hnewroot,hnewuntouched,_⟩ :=
        exists_next_original_boundary_forest_connector hΩ hΩc hΩk s hJ hdis hfront
          J hCJ hD hJD O hO hOJ hconnected hroot
      have hpC : p ∈ C := hJC ▸ hp
      have hCP' : C ∩ P = {p} := by simpa only [hJC] using hCP
      let F' : Set Plane → Set Plane := fun E => if E = C then P else F E
      have hFa : F' C = P := by simp only [F',ite_true]
      have hFold (E : Set Plane) (hE : E ∈ t) : F' E = F E := by
        have hEC : E ≠ C := fun h => hCt (h ▸ hE)
        simp only [F',ite_eq_right_iff]
        exact fun h => False.elim (hEC h)
      have hSub (E : Set Plane) (hE : E ∈ t) : F E ⊆ O :=
        fun z hz => mem_iUnion₂.mpr ⟨E,hE,hz⟩
      have hUnion : (⋃ E ∈ insert C t,F' E) = O ∪ P := by
        ext z
        constructor
        · intro hz
          obtain ⟨E,hE,hzE⟩ := mem_iUnion₂.mp hz
          rcases Finset.mem_insert.mp hE with hEC | hEt
          · right
            have hh : F' E = P := hEC ▸ hFa
            exact hh ▸ hzE
          · left
            exact mem_iUnion₂.mpr ⟨E,hEt,hFold E hEt ▸ hzE⟩
        · rintro (hzO | hzP)
          · obtain ⟨E,hEt,hzE⟩ := mem_iUnion₂.mp hzO
            exact mem_iUnion₂.mpr ⟨E,Finset.mem_insert_of_mem hEt,(hFold E hEt).symm ▸ hzE⟩
          · exact mem_iUnion₂.mpr ⟨C,Finset.mem_insert_self C t,hFa.symm ▸ hzP⟩
      refine ⟨F',?_,?_,?_,?_,?_⟩
      · intro E hE
        rcases Finset.mem_insert.mp hE with hEC | hEt
        · subst E
          rw [hFa]
          exact ⟨p,hpC,q,hq,hpq,hpoly,harc,fun z hz => (hinside hz).1,hmeet,hCP',hDP,hclosure⟩
        · rw [hFold E hEt]
          exact hgeom E hEt
      · intro E hE K hK hEK
        by_cases hEC : E = C
        · have hKC : K ≠ C := fun h => hEK (hEC.trans h.symm)
          have hKt : K ∈ t := (Finset.mem_insert.mp hK).resolve_left hKC
          rw [hEC,hFa,hFold K hKt]
          exact hPO.mono_right (hSub K hKt)
        · have hEt : E ∈ t := (Finset.mem_insert.mp hE).resolve_left hEC
          by_cases hKC : K = C
          · rw [hKC,hFa,hFold E hEt]
            exact (hPO.mono_right (hSub E hEt)).symm
          · have hKt : K ∈ t := (Finset.mem_insert.mp hK).resolve_left hKC
            rw [hFold E hEt,hFold K hKt]
            exact hpair E hEt K hKt hEK
      · rw [hUnion]
        exact hnewconn
      · rw [hUnion]
        exact hnewroot
      · intro E hEs hEt hED
        have hEC : E ≠ C := fun h => hEt (Finset.mem_insert.mpr (Or.inl h))
        have hEold : E ∉ t := fun h => hEt (Finset.mem_insert_of_mem h)
        rw [hUnion]
        exact hnewuntouched E hEs (by simpa only [hJC] using hEC) hED
          (huntouched E hEs hEold hED)

end MCWDClassification
