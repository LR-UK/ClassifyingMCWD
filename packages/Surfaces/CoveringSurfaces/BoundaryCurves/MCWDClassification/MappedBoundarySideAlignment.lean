module
public import MCWDClassification.CommonAxisSideAlignment
public import MCWDClassification.AnalyticBranchSheetIndicator
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- The zero axis of a constructed occupied-side branch chart is the ACTUAL
mapped source-frontier branch, locally on the retained common count domain. -/
theorem mapped_boundary_branch_axis_of_sheet_coordinate
    {f : ℂ → ℂ} {C : Set ℂ} (_hC : IsOpen C)
    (q t : OpenPartialHomeomorph ℂ ℂ) (hq : (q : ℂ → ℂ) = f)
    (ha : AnalyticOnNhd ℂ q q.source) (hts : t.source = q.target)
    (O : Set ℂ) (hOo : IsOpen O) (hOsub : O ⊆ q.target)
    (hcount : ∀ y ∈ O,fibreMultiplicity f (C ∩ q.source) y =
      if (t y).re < 0 then 1 else 0) :
    ∀ y ∈ O,y ∈ f '' (frontier C ∩ q.source) ↔ (t y).re = 0 := by
  classical
  let A := q.target ∩ q.symm ⁻¹' C
  have hqimage : q.IsImage C A := by
    intro z hz
    change (q z ∈ q.target ∧ q.symm (q z) ∈ C) ↔ z ∈ C
    simp only [q.map_source hz,q.left_inv hz,true_and]
  have hAimage (y : ℂ) (hy : y ∈ q.target) : y ∈ A ↔ y ∈ f '' (C ∩ q.source) := by
    constructor
    · intro h
      refine ⟨q.symm y,⟨h.2,q.map_target hy⟩,?_⟩
      rw [← hq,q.right_inv hy]
    · rintro ⟨z,⟨hzC,hzq⟩,hzy⟩
      refine ⟨hy,?_⟩
      have hh : q.symm y = z := by rw [← hzy,← hq,q.left_inv hzq]
      change q.symm y ∈ C
      rw [hh]
      exact hzC
  have hside (y : ℂ) (hy : y ∈ O) : y ∈ A ↔ (t y).re < 0 := by
    rw [hAimage y (hOsub hy)]
    have hfa : AnalyticOnNhd ℂ f q.source := by simpa only [hq] using ha
    have hfi : InjOn f q.source := by simpa only [hq] using q.injOn
    have hh := (fibreMultiplicity_eq_indicator_of_injective_source q.open_source hfa hfi inter_subset_right y).symm.trans (hcount y hy)
    constructor
    · intro himg
      by_contra hneg
      exact (one_ne_zero : (1 : ℕ∞) ≠ 0) (by simpa only [ite_eq_left himg,ite_eq_right hneg] using hh)
    · intro hneg
      by_contra himg
      exact (zero_ne_one : (0 : ℕ∞) ≠ 1) (by simpa only [ite_eq_right himg,ite_eq_left hneg] using hh)
  let u := t.restr O
  have hus : u.source = t.source ∩ O := t.restr_source' O hOo
  have huimage : u.IsImage A {z : ℂ | z.re < 0} := by
    intro y hy
    exact (hside y (hus ▸ hy).2).symm
  have htfront : ∀ y ∈ O,y ∈ frontier A ↔ (t y).re = 0 := by
    have hh := huimage.frontier
    rw [Complex.frontier_setOfPred_re_lt] at hh
    intro y hy
    exact (hh.apply_mem_iff (hus.symm ▸ ⟨hts.symm ▸ hOsub hy,hy⟩)).symm
  intro y hy
  have hyt := hOsub hy
  have hpre : y ∈ f '' (frontier C ∩ q.source) ↔ q.symm y ∈ frontier C := by
    constructor
    · rintro ⟨z,⟨hz,hzq⟩,hzy⟩
      have hh : q.symm y = z := by rw [← hzy,← hq,q.left_inv hzq]
      rw [hh]
      exact hz
    · intro hz
      refine ⟨q.symm y,⟨hz,q.map_target hyt⟩,?_⟩
      rw [← hq,q.right_inv hyt]
  exact hpre.trans ((hqimage.frontier.symm_apply_mem_iff hyt).trans (htfront y hy))

/-- Actual mapped frontier branches sharing a regular target-edge germ
derive their agree/opposite side labels on ONE neighbourhood. No orientation
or side-count conclusion is assumed. -/
theorem exists_finite_side_alignment_of_mapped_boundary_germs {β : Type*} [Fintype β]
    {f : ℂ → ℂ} {C S : Set ℂ} (hC : IsOpen C)
    (q t : β → OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
    (hq : ∀ i,(q i : ℂ → ℂ) = f)
    (ha : ∀ i,AnalyticOnNhd ℂ (q i) (q i).source)
    (hts : ∀ i,(t i).source = (q i).target)
    (O : Set ℂ) (hOo : IsOpen O) (hpO : p ∈ O) (hOsub : ∀ i,O ⊆ (q i).target)
    (hcount : ∀ i,∀ y ∈ O,fibreMultiplicity f (C ∩ (q i).source) y =
      if (t i y).re < 0 then 1 else 0) (ht0 : ∀ i,t i p = 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : p ∈ e.source) (he0 : e p = 0)
    (hS : ∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0)
    (hgerm : ∀ i,∀ᶠ w in 𝓝 p,w ∈ f '' (frontier C ∩ (q i).source) ↔ w ∈ S) :
    ∃ (V : Set ℂ) (σ : β → Bool),IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧
      (∀ i,V ⊆ (t i).source) ∧
      ∀ i,∀ w ∈ V,(t i w).re < 0 ↔ if σ i then (e w).re < 0 else 0 < (e w).re := by
  apply exists_finite_side_alignment_of_common_axis_germs e t p hpe he0
    (fun i => (hts i).symm ▸ hOsub i hpO) ht0
  intro i
  filter_upwards [hgerm i,hOo.mem_nhds hpO,e.open_source.mem_nhds hpe] with w hw hwO hwe
  exact (mapped_boundary_branch_axis_of_sheet_coordinate hC (q i) (t i) (hq i) (ha i) (hts i) O hOo (hOsub i) (hcount i) w hwO).symm.trans
    (hw.trans (hS w hwe))
end MCWDClassification
