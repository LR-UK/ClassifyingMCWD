module
public import MCWDClassification.RegularCoordinateCurvePlaques
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- A chosen real-axis edge chart supplies ACTUAL connected two-sided
plaques inside any prescribed neighbourhood, with the negative/positive
coordinate side identification retained. -/
theorem exists_oriented_twoSidedCurvePlaque_of_real_axis
    (e : OpenPartialHomeomorph ℂ ℂ) (S : Set ℂ) (p : ℂ)
    (hp : p ∈ e.source) (he0 : e p = 0)
    (haxis : ∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0)
    (A : Set ℂ) (hAo : IsOpen A) (hpA : p ∈ A) :
    ∃ P : TwoSidedCurvePlaque S p,P.neighborhood ⊆ A ∩ e.source ∧
      ∀ w ∈ P.neighborhood,
        (w ∈ P.lower ↔ (e w).re < 0) ∧ (w ∈ P.upper ↔ 0 < (e w).re) := by
  let c := e.restr A
  have hcs : c.source = e.source ∩ A := e.restr_source' A hAo
  have hpc : p ∈ c.source := hcs.symm ▸ ⟨hp,hpA⟩
  have hc0 : c p = 0 := he0
  have hzT : (0 : ℂ) ∈ c.target := by rw [← hc0]; exact c.map_source hpc
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp c.open_target 0 hzT
  let V := c.source ∩ c ⁻¹' ball (0 : ℂ) r
  let L := ball (0 : ℂ) r ∩ {z : ℂ | z.re < 0}
  let R := ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.re}
  have hLt : L ⊆ c.target := fun _ hz => hball hz.1
  have hRt : R ⊆ c.target := fun _ hz => hball hz.1
  have hLo : IsOpen L := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hRo : IsOpen R := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hLc : IsPreconnected L := ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hRc : IsPreconnected R := ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hLchar (w : ℂ) : w ∈ c.symm '' L ↔ w ∈ V ∧ (e w).re < 0 := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzt := hLt hz
      refine ⟨⟨c.map_target hzt,?_⟩,?_⟩
      · simpa only [mem_preimage,c.right_inv hzt] using hz.1
      · change (c (c.symm z)).re < 0
        rw [c.right_inv hzt]
        exact hz.2
    · rintro ⟨hw,hneg⟩
      exact ⟨c w,⟨hw.2,hneg⟩,c.left_inv hw.1⟩
  have hRchar (w : ℂ) : w ∈ c.symm '' R ↔ w ∈ V ∧ 0 < (e w).re := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzt := hRt hz
      refine ⟨⟨c.map_target hzt,?_⟩,?_⟩
      · simpa only [mem_preimage,c.right_inv hzt] using hz.1
      · change 0 < (c (c.symm z)).re
        rw [c.right_inv hzt]
        exact hz.2
    · rintro ⟨hw,hpos⟩
      exact ⟨c w,⟨hw.2,hpos⟩,c.left_inv hw.1⟩
  have hVbound : V ⊆ A ∩ e.source := fun _ hw => ⟨(hcs ▸ hw.1).2,(hcs ▸ hw.1).1⟩
  refine ⟨{
    neighborhood := V
    lower := c.symm '' L
    upper := c.symm '' R
    neighborhood_open := c.isOpen_inter_preimage isOpen_ball
    mem_neighborhood := ⟨hpc,by change c p ∈ ball (0 : ℂ) r; rw [hc0]; exact mem_ball_self hr⟩
    lower_open := c.isOpen_image_symm_of_subset_target hLo hLt
    upper_open := c.isOpen_image_symm_of_subset_target hRo hRt
    lower_connected := hLc.image c.symm (c.continuousOn_symm.mono hLt)
    upper_connected := hRc.image c.symm (c.continuousOn_symm.mono hRt)
    disjoint := by
      apply Set.disjoint_left.mpr
      intro w hwL hwR
      exact (not_lt_of_gt (hLchar w |>.mp hwL).2) (hRchar w |>.mp hwR).2
    union_eq := by
      ext w
      rw [mem_union,hLchar,hRchar]
      have hiff : w ∈ V → (w ∈ S ↔ (e w).re = 0) := fun hw => haxis w (hVbound hw).2
      constructor
      · rintro (⟨hw,hneg⟩ | ⟨hw,hpos⟩)
        · exact ⟨hw,fun h => (ne_of_lt hneg) ((hiff hw).mp h)⟩
        · exact ⟨hw,fun h => (ne_of_gt hpos) ((hiff hw).mp h)⟩
      · rintro ⟨hw,hn⟩
        have hne : (e w).re ≠ 0 := fun h => hn ((hiff hw).mpr h)
        exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨hw,h⟩) (fun h => Or.inr ⟨hw,h⟩)
    approaches := by
      rintro w ⟨hwS,hwV⟩
      have hwt := c.map_source hwV.1
      have hzero : (c w).re = 0 := (haxis w (hVbound hwV).2).mp hwS
      have hcont := c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hwt)
      have hclL : c w ∈ closure {z : ℂ | z.re < 0} := by
        rw [Complex.closure_setOfPred_re_lt]
        exact hzero.le
      have hclR : c w ∈ closure {z : ℂ | 0 < z.re} := by
        rw [Complex.closure_setOfPred_lt_re]
        exact hzero.ge
      have hl := mem_closure_image hcont (mem_closure_inter_of_open_neighborhood isOpen_ball hwV.2 hclL)
      have hr' := mem_closure_image hcont (mem_closure_inter_of_open_neighborhood isOpen_ball hwV.2 hclR)
      rw [c.left_inv hwV.1] at hl hr'
      exact ⟨hl,hr'⟩
    },hVbound,?_⟩
  intro w hw
  exact ⟨(hLchar w).trans (and_iff_right hw),(hRchar w).trans (and_iff_right hw)⟩
end MCWDClassification

