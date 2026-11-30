module
public import MCWDClassification.AnalyticArcRealCharts
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section
noncomputable section
open Set Function
open scoped Topology
namespace MCWDClassification

/-- Explicit corner rounding: the negative quadrant becomes a lower
half-plane. This is an ambient homeomorphism, not a boundary chart assumption. -/
def negativeQuadrantCornerHomeomorph : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re-z.im,max z.re z.im⟩
  invFun w := ⟨w.im+min w.re 0,w.im-max w.re 0⟩
  left_inv z := by
    apply Complex.ext <;> dsimp
    · by_cases h : z.re ≤ z.im
      · rw [max_eq_right h,min_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith),min_eq_right (by linarith)]
        ring
    · by_cases h : z.re ≤ z.im
      · rw [max_eq_right h,max_eq_right (by linarith)]
        ring
      · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
        ring
  right_inv z := by
    apply Complex.ext <;> dsimp
    · by_cases h : z.re ≤ 0
      · rw [min_eq_left h,max_eq_right h]
        ring
      · rw [min_eq_right (by linarith),max_eq_left (by linarith)]
        ring
    · by_cases h : z.re ≤ 0
      · simp only [min_eq_left h,max_eq_right h]
        rw [max_eq_right (by linarith)]
        ring
      · have hp : 0 ≤ z.re := le_of_not_ge h
        simp only [min_eq_right hp,max_eq_left hp]
        rw [max_eq_left (by linarith)]
        ring
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_re.sub Complex.continuous_im).prodMk
      (Complex.continuous_re.max Complex.continuous_im))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_im.add (Complex.continuous_re.min continuous_const)).prodMk
      (Complex.continuous_im.sub (Complex.continuous_re.max continuous_const)))

@[simp] theorem negativeQuadrantCornerHomeomorph_zero :
    negativeQuadrantCornerHomeomorph 0 = 0 := by
  change (⟨(0 : ℝ)-0,max (0 : ℝ) 0⟩ : ℂ) = 0
  apply Complex.ext <;> norm_num

theorem negativeQuadrantCornerHomeomorph_im_lt_zero (z : ℂ) :
    (negativeQuadrantCornerHomeomorph z).im < 0 ↔ z.re < 0 ∧ z.im < 0 := by
  exact max_lt_iff

/-- Its zero-height axis is exactly the two negative coordinate rays,
including their common endpoint. This gives the actual corner's two branches. -/
theorem negativeQuadrantCornerHomeomorph_im_eq_zero (z : ℂ) :
    (negativeQuadrantCornerHomeomorph z).im = 0 ↔
      z.re ≤ 0 ∧ z.im ≤ 0 ∧ (z.re = 0 ∨ z.im = 0) := by
  change max z.re z.im = 0 ↔ _
  constructor
  · intro h
    have h1 : z.re ≤ 0 := le_max_left z.re z.im |>.trans h.le
    have h2 : z.im ≤ 0 := le_max_right z.re z.im |>.trans h.le
    refine ⟨h1,h2,?_⟩
    by_cases he : z.re = 0
    · exact Or.inl he
    · exact Or.inr (by rcases max_cases z.re z.im with ⟨hm,_⟩ | ⟨hm,_⟩; exact (he (hm.symm.trans h)).elim; exact hm.symm.trans h)
  · rintro ⟨h1,h2,hz|hz⟩
    · rw [hz,max_eq_left h2]
    · rw [hz,max_eq_right h1]

end MCWDClassification


