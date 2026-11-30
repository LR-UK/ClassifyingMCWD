module
public import MCWDClassification.OriginalBoundaryConnectorSpineGluing
public import MCWDClassification.ClosedObstacleJordanCrosscutSelection
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification

/-- Actual final CHAIN closure. The two end boundaries and old closed
physical cuts determine fresh closing endpoints and a proper polygonal
cut. Boundary joining arcs then construct a genuine global Jordan seam
containing ALL old cuts and the new cut, with no other points inside Ω.
No seam or bank incidence conclusion is an input. -/
theorem exists_original_boundary_chain_jordan_seam_closure
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {O A C D : Set Plane} {a b : Plane}
    (hO : IsClosed O) (hConn : IsConnected (Ω \ O))
    (hOA : O ⊆ A) (hAO : A ⊆ O ∪ frontier Ω) (hA : IsArcBetween A a b)
    (haO : a ∈ O) (hbO : b ∈ O)
    (hC : C ∈ s) (hD : D ∈ s) (hCD : C ≠ D)
    (hAC : A ∩ C = {b}) (hAD : A ∩ D = {a}) :
    ∃ c ∈ C,∃ d ∈ D,c ≠ d ∧ ∃ P J : Set Plane,
      IsPolygonal P ∧ IsArcBetween P c d ∧ P \ {c,d} ⊆ Ω \ O ∧
      P ∩ frontier Ω = {c,d} ∧ Disjoint P O ∧ P ⊆ closure Ω ∧
      TauCeti.IsJordanCurve J ∧ O ∪ P ⊆ J ∧ J ⊆ (O ∪ P) ∪ frontier Ω ∧
      Ω ∩ J = Ω ∩ (O ∪ P) := by
  have hCO : (C ∩ O).Finite := (finite_singleton b).subset (by
    intro z hz
    exact hAC ▸ ⟨hOA hz.2,hz.1⟩)
  have hDO : (D ∩ O).Finite := (finite_singleton a).subset (by
    intro z hz
    exact hAD ▸ ⟨hOA hz.2,hz.1⟩)
  obtain ⟨c,hc,d,hd,hcd,P,hpoly,hP,hin,hmeet,hPO,hCP,hDP,_,hPcl,_⟩ :=
    exists_polygonal_crosscut_between_original_frontiers_off_obstacle hΩ hΩk s hJ hdis hfront
      O hO hConn hC hD hCD hCO hDO
  have hbc : b ≠ c := by
    intro he
    exact disjoint_left.mp hPO hP.left_mem (he ▸ hbO)
  have hda : d ≠ a := by
    intro he
    exact disjoint_left.mp hPO hP.right_mem (he.symm ▸ haO)
  have hb : b ∈ C := (show b ∈ A ∩ C from hAC.symm ▸ mem_singleton b).2
  have ha : a ∈ D := (show a ∈ A ∩ D from hAD.symm ▸ mem_singleton a).2
  have hAP : Disjoint A P := by
    apply disjoint_left.mpr
    intro z hzA hzP
    rcases hAO hzA with hzO | hzF
    · exact disjoint_left.mp hPO hzP hzO
    have he : z ∈ ({c,d} : Set Plane) := hmeet ▸ ⟨hzP,hzF⟩
    rcases mem_insert_iff.mp he with hzc | hzd
    · have hzb : z = b := mem_singleton_iff.mp (hAC ▸ ⟨hzA,hzc.symm ▸ hc⟩)
      exact hbc (hzb.symm.trans hzc)
    · have heq : z = d := mem_singleton_iff.mp hzd
      have hza : z = a := mem_singleton_iff.mp (hAD ▸ ⟨hzA,heq.symm ▸ hd⟩)
      exact hda (heq.symm.trans hza)
  obtain ⟨B,E,hB,hBC,hE,hED,hSeam,hSubset⟩ :=
    connector_spine_close_through_two_original_boundaries hA (hJ C hC) (hJ D hD)
      (hdis C hC D hD hCD) hb hc hbc ha hd hda hAC hAD hP
      (by rw [inter_comm]; exact hCP) (by rw [inter_comm]; exact hDP) hAP
  let J := ((A ∪ B) ∪ P) ∪ E
  have hOldNew : O ∪ P ⊆ J := union_subset
    (hOA.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (subset_union_right.trans subset_union_left)
  have hIn : J ⊆ (O ∪ P) ∪ frontier Ω := by
    intro z hz
    rcases hSubset hz with (hzA | hzP) | hzCD
    · rcases hAO hzA with hzO | hzF
      · exact Or.inl (Or.inl hzO)
      · exact Or.inr hzF
    · exact Or.inl (Or.inr hzP)
    · apply Or.inr
      rcases hzCD with hzC | hzD
      · exact hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hzC⟩
      · exact hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hzD⟩
  refine ⟨c,hc,d,hd,hcd,P,J,hpoly,hP,hin,hmeet,hPO,hPcl,hSeam,hOldNew,hIn,?_⟩
  apply Subset.antisymm
  · intro z hz
    rcases hIn hz.2 with hzOP | hzF
    · exact ⟨hz.1,hzOP⟩
    · exact False.elim (hzF.2 (hΩ.interior_eq.symm ▸ hz.1))
  · exact inter_subset_inter_right Ω hOldNew

end MCWDClassification
