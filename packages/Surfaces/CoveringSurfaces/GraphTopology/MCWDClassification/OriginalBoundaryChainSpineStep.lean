module
public import MCWDClassification.OriginalBoundaryConnectorSpineGluing
public import MCWDClassification.OriginalBoundaryForestConnectorStep
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1400000
namespace MCWDClassification

/-- The ACTUAL next step of the boundary-CHAIN selection. An original
untouched boundary E is joined to the current end boundary C by a new
proper polygonal cut off ALL old cuts. The boundary joining subarc and
new injective spine are constructed. Every other original boundary keeps
its exact old spine intersection; remaining-domain connectedness is proved.
No fresh endpoint/new arc/seam/nonseparation conclusion is an input. -/
theorem exists_next_original_boundary_chain_spine
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {O A C E : Set Plane} {a b : Plane}
    (hO : IsClosed O) (hConn : IsConnected (Ω \ O)) (hOA : O ⊆ A)
    (hAO : A ⊆ O ∪ frontier Ω) (hA : IsArcBetween A a b) (hbO : b ∈ O)
    (hC : C ∈ s) (hE : E ∈ s) (hEC : E ≠ C)
    (hAC : A ∩ C = {b}) (hAE : Disjoint A E)
    (J : PolygonalCircle) (hJE : J.carrier = E) :
    ∃ c ∈ C,∃ d ∈ E,c ≠ d ∧ ∃ P B : Set Plane,
      IsPolygonal P ∧ IsArcBetween P c d ∧ P \ {c,d} ⊆ Ω \ O ∧
      P ∩ frontier Ω = {c,d} ∧ Disjoint P O ∧ Disjoint A P ∧
      IsArcBetween B b c ∧ B ⊆ C ∧
      IsArcBetween ((A ∪ B) ∪ P) a d ∧
      ((A ∪ B) ∪ P) ∩ E = {d} ∧
      O ∪ P ⊆ (A ∪ B) ∪ P ∧ ((A ∪ B) ∪ P) ⊆ (O ∪ P) ∪ frontier Ω ∧
      (∀ D ∈ s,D ≠ C → D ≠ E → ((A ∪ B) ∪ P) ∩ D = A ∩ D) ∧
      IsClosed (O ∪ P) ∧ IsConnected (Ω \ (O ∪ P)) ∧ P ⊆ closure Ω := by
  have hOC : (C ∩ O).Finite := (finite_singleton b).subset (by
    intro z hz
    exact hAC ▸ ⟨hOA hz.2,hz.1⟩)
  have hOE : Disjoint O E := hAE.mono_left hOA
  have hOJ : Disjoint O J.carrier := by simpa only [hJE] using hOE
  obtain ⟨d,hd,c,hc,hdc,P,hpoly,hPdC,hin,hmeet,hPO,hEP,hCP,hPcl,hclosed,hconn,_⟩ :=
    exists_next_original_boundary_forest_connector hΩ hΩc hΩk s hJ hdis hfront J
      (hJE.symm ▸ hE) hC (by simpa only [hJE] using hEC) O hO hOJ hConn hOC
  have hdE : d ∈ E := hJE ▸ hd
  have hEP' : E ∩ P = {d} := by simpa only [hJE] using hEP
  have hPC : P ∩ C = {c} := by rw [inter_comm]; exact hCP
  have hbC : b ∈ C := (show b ∈ A ∩ C from hAC.symm ▸ mem_singleton b).2
  have hbc : b ≠ c := by
    intro he
    exact disjoint_left.mp hPO hPdC.right_mem (he ▸ hbO)
  have hAP : Disjoint A P := by
    apply disjoint_left.mpr
    intro z hzA hzP
    rcases hAO hzA with hzO | hzF
    · exact disjoint_left.mp hPO hzP hzO
    have he : z ∈ ({d,c} : Set Plane) := hmeet ▸ ⟨hzP,hzF⟩
    rcases mem_insert_iff.mp he with hzd | hzc
    · exact disjoint_left.mp hAE hzA (hzd.symm ▸ hdE)
    · have heq : z = c := mem_singleton_iff.mp hzc
      have hzC : z ∈ C := heq.symm ▸ hc
      have hzb : z = b := mem_singleton_iff.mp (hAC ▸ ⟨hzA,hzC⟩)
      exact hbc (hzb.symm.trans heq)
  obtain ⟨B,hB,hBC,hSpine,_hOnC⟩ := connector_spine_extend_through_original_boundary
    hA (hJ C hC) hbC hc hbc hAC hPdC.reverse hPC hAP
  have hOnE : ((A ∪ B) ∪ P) ∩ E = {d} := by
    ext z
    constructor
    · rintro ⟨(hzA | hzB) | hzP,hzE⟩
      · exact False.elim (disjoint_left.mp hAE hzA hzE)
      · exact False.elim (disjoint_left.mp (hdis C hC E hE hEC.symm) (hBC hzB) hzE)
      · exact hEP' ▸ ⟨hzE,hzP⟩
    · rintro rfl
      exact ⟨Or.inr hPdC.left_mem,hdE⟩
  have hOther : ∀ D ∈ s,D ≠ C → D ≠ E → ((A ∪ B) ∪ P) ∩ D = A ∩ D := by
    intro D hD hDC hDE
    ext z
    constructor
    · rintro ⟨(hzA | hzB) | hzP,hzD⟩
      · exact ⟨hzA,hzD⟩
      · exact False.elim (disjoint_left.mp (hdis C hC D hD hDC.symm) (hBC hzB) hzD)
      · have hzF : z ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hzD⟩
        have he : z ∈ ({d,c} : Set Plane) := hmeet ▸ ⟨hzP,hzF⟩
        rcases mem_insert_iff.mp he with hzd | hzc
        · exact False.elim (disjoint_left.mp (hdis D hD E hE hDE) hzD (hzd.symm ▸ hdE))
        · have heq : z = c := mem_singleton_iff.mp hzc
          exact False.elim (disjoint_left.mp (hdis D hD C hC hDC) hzD (heq.symm ▸ hc))
    · exact fun hz => ⟨Or.inl (Or.inl hz.1),hz.2⟩
  refine ⟨c,hc,d,hdE,hdc.symm,P,B,hpoly,hPdC.reverse,?_,?_,hPO,hAP,hB,hBC,hSpine,hOnE,?_,?_,hOther,
    hclosed,hconn,hPcl⟩
  · simpa only [pair_comm] using hin
  · simpa only [pair_comm] using hmeet
  · exact union_subset (hOA.trans (subset_union_left.trans subset_union_left)) subset_union_right
  · rintro z ((hzA | hzB) | hzP)
    · rcases hAO hzA with hzO | hzF
      · exact Or.inl (Or.inl hzO)
      · exact Or.inr hzF
    · exact Or.inr (hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hBC hzB⟩)
    · exact Or.inl (Or.inr hzP)

end MCWDClassification
