module
public import MCWDClassification.JordanSeamCutBoundaryIncidence
public import MCWDClassification.DistinctJordanCrosscutTwoSides
public import Schoenflies.GeneralCrosscut
@[expose] public section
noncomputable section
open Set Function Schoenflies
set_option maxHeartbeats 1000000
namespace MCWDClassification

/-- Closing one proper polygonal cut along an ACTUAL Jordan seam identifies
its two restricted Jordan sides with the TWO ACTUAL components. The seam,
not their cardinality, supplies separation and the precise side labels. -/
theorem jordan_seam_closing_cut_actual_two_sides
    {U P J : Set Plane} {p q : Plane}
    (hU : IsOpen U) (hUc : IsConnected U) (hJ : TauCeti.IsJordanCurve J)
    (hP : IsArcBetween P p q) (hpoly : IsPolygonal P)
    (hp : p ∉ U) (hq : q ∉ U) (hin : P \ {p,q} ⊆ U)
    (hseam : U ∩ J = U ∩ P) :
    ∃ l ∈ U \ P,∃ r ∈ U \ P,
      connectedComponentIn (U \ P) l = U ∩ inside J ∧
      connectedComponentIn (U \ P) r = U ∩ outside J ∧
      connectedComponentIn (U \ P) l ≠ connectedComponentIn (U \ P) r ∧
      connectedComponentIn (U \ P) '' (U \ P) =
        {connectedComponentIn (U \ P) l,connectedComponentIn (U \ P) r} := by
  have hj := jordan_curve_isSeparating hJ
  have hsub : U \ P ⊆ Jᶜ := by
    intro z hz hzJ
    exact hz.2 ((hseam ▸ (show z ∈ U ∩ J from ⟨hz.1,hzJ⟩)).2)
  obtain ⟨w,hwP,hwEnds⟩ := Set.not_subset.mp hP.not_subset_pair
  have hwU := hin ⟨hwP,hwEnds⟩
  have hwJ : w ∈ J := (hseam.symm ▸ (show w ∈ U ∩ P from ⟨hwU,hwP⟩)).2
  have hwI : w ∈ closure (inside J) := frontier_subset_closure (hj.frontier_inside.symm ▸ hwJ)
  have hwO : w ∈ closure (outside J) := frontier_subset_closure (hj.frontier_outside.symm ▸ hwJ)
  obtain ⟨l,hlU,hlI⟩ := mem_closure_iff.mp hwI U hU hwU
  obtain ⟨r,hrU,hrO⟩ := mem_closure_iff.mp hwO U hU hwU
  have hl : l ∈ U \ P := by
    refine ⟨hlU,?_⟩
    intro hlP
    exact hlI.1 ((hseam.symm ▸ (show l ∈ U ∩ P from ⟨hlU,hlP⟩)).2)
  have hr : r ∈ U \ P := by
    refine ⟨hrU,?_⟩
    intro hrP
    exact hrO.1 ((hseam.symm ▸ (show r ∈ U ∩ P from ⟨hrU,hrP⟩)).2)
  have hleft : connectedComponentIn (U \ P) l ⊆ inside J := by
    rw [←hj.connectedComponentIn_eq_inside hlI]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hl) ((connectedComponentIn_subset (U \ P) l).trans hsub)
  have hright : connectedComponentIn (U \ P) r ⊆ outside J := by
    rw [←hj.connectedComponentIn_eq_outside hrO]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hr) ((connectedComponentIn_subset (U \ P) r).trans hsub)
  have hne : connectedComponentIn (U \ P) l ≠ connectedComponentIn (U \ P) r := by
    intro he
    exact disjoint_left.mp disjoint_inside_outside hlI (hright (he ▸ mem_connectedComponentIn hl))
  obtain ⟨_,a,ha,b,hb,hcover⟩ := polygonal_crosscut_component_range_subset_pair
    hU hUc.isPreconnected hP hpoly hp hq hin
  have hlmem := hcover (mem_image_of_mem (connectedComponentIn (U \ P)) hl)
  have hrmem := hcover (mem_image_of_mem (connectedComponentIn (U \ P)) hr)
  have hFull : connectedComponentIn (U \ P) '' (U \ P) =
      {connectedComponentIn (U \ P) l,connectedComponentIn (U \ P) r} := by
    apply Subset.antisymm
    · intro S hS
      have hSmem := hcover hS
      simp only [mem_insert_iff,mem_singleton_iff] at hlmem hrmem hSmem ⊢
      aesop
    · intro S hS
      rcases mem_insert_iff.mp hS with he | he
      · exact he ▸ mem_image_of_mem (connectedComponentIn (U \ P)) hl
      · exact mem_singleton_iff.mp he ▸ mem_image_of_mem (connectedComponentIn (U \ P)) hr
  have hChoice : ∀ z ∈ U \ P,connectedComponentIn (U \ P) z = connectedComponentIn (U \ P) l ∨
      connectedComponentIn (U \ P) z = connectedComponentIn (U \ P) r := by
    intro z hz
    have hh := hFull ▸ mem_image_of_mem (connectedComponentIn (U \ P)) hz
    simpa only [mem_insert_iff,mem_singleton_iff] using hh
  have hLI : connectedComponentIn (U \ P) l = U ∩ inside J := by
    apply Subset.antisymm
    · exact fun z hz => ⟨((connectedComponentIn_subset (U \ P) l) hz).1,hleft hz⟩
    · intro z hz
      have hzP : z ∉ P := by
        intro hzP
        exact hz.2.1 ((hseam.symm ▸ (show z ∈ U ∩ P from ⟨hz.1,hzP⟩)).2)
      have hzm : z ∈ U \ P := ⟨hz.1,hzP⟩
      rcases hChoice z hzm with he | he
      · exact he ▸ mem_connectedComponentIn hzm
      · exact False.elim (disjoint_left.mp disjoint_inside_outside hz.2
          (hright (he ▸ mem_connectedComponentIn hzm)))
  have hRO : connectedComponentIn (U \ P) r = U ∩ outside J := by
    apply Subset.antisymm
    · exact fun z hz => ⟨((connectedComponentIn_subset (U \ P) r) hz).1,hright hz⟩
    · intro z hz
      have hzP : z ∉ P := by
        intro hzP
        exact hz.2.1 ((hseam.symm ▸ (show z ∈ U ∩ P from ⟨hz.1,hzP⟩)).2)
      have hzm : z ∈ U \ P := ⟨hz.1,hzP⟩
      rcases hChoice z hzm with he | he
      · exact False.elim (disjoint_left.mp disjoint_inside_outside
          (hleft (he ▸ mem_connectedComponentIn hzm)) hz.2)
      · exact he ▸ mem_connectedComponentIn hzm
  exact ⟨l,hl,r,hr,hLI,hRO,hne,hFull⟩

end MCWDClassification
