module
public import MCWDClassification.ComponentFrontierExactGerm
public import MCWDClassification.RadialTransverseCornerFrontier
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- Reflect the first coordinate, retaining the radial coordinate. -/
def halfBranchReReflection : ℂ ≃ₜ ℂ where
  toFun z := ⟨-z.re,z.im⟩
  invFun z := ⟨-z.re,z.im⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.neg.prodMk Complex.continuous_im)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.neg.prodMk Complex.continuous_im)

/-- Keep the actual two unrounded coordinate half-axes in a quadrant frontier. -/
theorem frontier_of_local_negative_quadrant
    {F : Set ℂ} (q : OpenPartialHomeomorph ℂ ℂ)
    (hF : ∀ w ∈ q.source, w ∈ F ↔ (q w).re < 0 ∧ (q w).im < 0) :
    ∀ w ∈ q.source, w ∈ frontier F ↔
      (q w).re ≤ 0 ∧ (q w).im ≤ 0 ∧ ((q w).re = 0 ∨ (q w).im = 0) := by
  let c := q.trans negativeQuadrantCornerHomeomorph.toOpenPartialHomeomorph
  have hc : ∀ w ∈ c.source, w ∈ F ↔ (c w).im < 0 := by
    intro w hw
    exact (hF w hw.1).trans (negativeQuadrantCornerHomeomorph_im_lt_zero (q w)).symm
  intro w hw
  exact (frontier_axis_of_local_lower_halfplane c F hc w ⟨hw, mem_univ _⟩).trans
    (negativeQuadrantCornerHomeomorph_im_eq_zero (q w))

/-- Actual radial transversality constructs the unrounded quadrant coordinate.
The original circle is the second axis; the original boundary is the first.
Both occupied-side choices are derived from the supplied ordinary local side
certificate, which the actual Jordan-domain wrapper proves independently. -/
theorem exists_radial_cut_quadrant_coordinate
    {W : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (t R : ℝ)
    (hp : p ∈ e.source) (hei : AnalyticOnNhd ℂ e.symm e.target)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hR : 0 < R) (hpR : p ∈ sphere (0 : ℂ) R)
    (hψ : DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0)
    (hside : (∀ w ∈ e.source, w ∈ W ↔ (e w).re < 0) ∨
      (∀ w ∈ e.source, w ∈ W ↔ 0 < (e w).re)) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ, p ∈ q.source ∧ q.source ⊆ e.source ∧ q p = 0 ∧
      (∀ w ∈ q.source, ((q w).re = 0 ↔ (e w).re = 0) ∧ (q w).im = ‖w‖^2-R^2) ∧
      (∀ w ∈ q.source, w ∈ W ↔ (q w).re < 0) ∧
      ∀ w ∈ q.source, w ∈ W ∩ ball (0 : ℂ) R ↔ (q w).re < 0 ∧ (q w).im < 0 := by
  obtain ⟨q,hpq,hqs,hq0,hq⟩ := exists_radial_transverse_two_coordinate e p t R hp hei ht hpt hR hpR hψ hd
  have hball (w : ℂ) : w ∈ ball (0 : ℂ) R ↔ ‖w‖^2-R^2 < 0 := by
    simp only [mem_ball,dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  rcases hside with hleft | hright
  · refine ⟨q,hpq,hqs,hq0,?_,?_,?_⟩
    · intro w hw
      exact ⟨by rw [(hq w hw).1],(hq w hw).2⟩
    · intro w hw
      rw [(hq w hw).1]
      exact hleft w (hqs hw)
    · intro w hw
      rw [mem_inter_iff,hleft w (hqs hw),hball,(hq w hw).1,(hq w hw).2]
  · let d := q.trans halfBranchReReflection.toOpenPartialHomeomorph
    refine ⟨d,⟨hpq,mem_univ _⟩,fun _ hw => hqs hw.1,?_,?_,?_,?_⟩
    · change halfBranchReReflection (q p) = 0
      rw [hq0]
      change (⟨-(0 : ℝ),0⟩ : ℂ) = 0
      apply Complex.ext <;> norm_num
    · intro w hw
      change (-(q w).re = 0 ↔ (e w).re = 0) ∧ (q w).im = ‖w‖^2-R^2
      rw [(hq w hw.1).1]
      exact ⟨neg_eq_zero,(hq w hw.1).2⟩
    · intro w hw
      change w ∈ W ↔ -(q w).re < 0
      rw [(hq w hw.1).1,neg_lt_zero]
      exact hright w (hqs hw.1)
    · intro w hw
      change (w ∈ W ∧ w ∈ ball (0 : ℂ) R) ↔ -(q w).re < 0 ∧ (q w).im < 0
      rw [hright w (hqs hw.1),hball,(hq w hw.1).1,(hq w hw.1).2,neg_lt_zero]

/-- The actual selected component has the SAME two unrounded half-axes after
one neighbourhood restriction. This retains physical component-frontier
identity from the existing two-sided plaque propagation proof. -/
theorem exists_component_negative_quadrant_frontier_coordinate
    {F : Set ℂ} (hF : IsOpen F) (a : ℂ) {p : ℂ}
    (hpF : p ∈ frontier (connectedComponentIn F a))
    (q : OpenPartialHomeomorph ℂ ℂ) (hp : p ∈ q.source) (hq0 : q p = 0)
    (hquad : ∀ w ∈ q.source, w ∈ F ↔ (q w).re < 0 ∧ (q w).im < 0) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ V ⊆ q.source ∧
      ∀ w ∈ V, w ∈ frontier (connectedComponentIn F a) ↔
        (q w).re ≤ 0 ∧ (q w).im ≤ 0 ∧ ((q w).re = 0 ∨ (q w).im = 0) := by
  let c := q.trans negativeQuadrantCornerHomeomorph.toOpenPartialHomeomorph
  have hc : ∀ w ∈ c.source, w ∈ F ↔ (c w).im < 0 := by
    intro w hw
    exact (hquad w hw.1).trans (negativeQuadrantCornerHomeomorph_im_lt_zero (q w)).symm
  have hpc : p ∈ c.source := ⟨hp,mem_univ _⟩
  have hc0 : c p = 0 := by
    change negativeQuadrantCornerHomeomorph (q p) = 0
    rw [hq0,negativeQuadrantCornerHomeomorph_zero]
  obtain ⟨d,hpd,hd0,hdaxis⟩ := exists_frontier_axis_of_local_lower_halfplane c F p hpc hc0 hc
  have hgerm := frontier_connectedComponentIn_eventually_eq_of_axis hF a hpF d hpd hd0 hdaxis
  obtain ⟨V,hV,hVo,hpV⟩ := _root_.mem_nhds_iff.mp hgerm
  refine ⟨V ∩ q.source,hVo.inter q.open_source,⟨hpV,hp⟩,inter_subset_right,?_⟩
  intro w hw
  exact (hV hw.1).trans (frontier_of_local_negative_quadrant q hquad w hw.2)
end MCWDClassification
