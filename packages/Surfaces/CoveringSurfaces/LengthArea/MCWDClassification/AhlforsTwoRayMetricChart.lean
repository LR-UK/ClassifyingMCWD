module
public import MCWDClassification.AhlforsStraightCrosscut
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section
noncomputable section
open Set Metric
open scoped ENNReal NNReal
namespace MCWDClassification

/-- An actual vertical graph shear, with its explicit continuous inverse. -/
def verticalGraphShear (g : ℝ → ℝ) (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im - g z.re⟩
  invFun w := ⟨w.re, w.im + g w.re⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.sub (hg.comp Complex.continuous_re)))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.add (hg.comp Complex.continuous_re)))

theorem verticalGraphShear_axis (g : ℝ → ℝ) (hg : Continuous g) (z : ℂ) :
    (verticalGraphShear g hg z).im = 0 ↔ z.im = g z.re := sub_eq_zero

theorem verticalGraphShear_upper (g : ℝ → ℝ) (hg : Continuous g) (z : ℂ) :
    0 < (verticalGraphShear g hg z).im ↔ g z.re < z.im := sub_pos

/-- The quantitative estimate for the shear is derived from the graph's
ordinary Lipschitz bound; this helper is instantiated below with explicit slopes. -/
theorem verticalGraphShear_lipschitz {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) : LipschitzWith (1+K) (verticalGraphShear g hg.continuous) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have he : verticalGraphShear g hg.continuous z - verticalGraphShear g hg.continuous w =
      (z-w) - ((g z.re-g w.re : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext
    · change z.re-w.re = ((z-w) - ((g z.re-g w.re : ℝ) : ℂ)*Complex.I).re
      simp
    · change z.im-g z.re-(w.im-g w.re) = ((z-w) - ((g z.re-g w.re : ℝ) : ℂ)*Complex.I).im
      simp
      ring
  have hr : |z.re-w.re| ≤ ‖z-w‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z-w)
  have hh := hg.dist_le_mul z.re w.re
  rw [Real.dist_eq,Real.dist_eq] at hh
  have hb : |g z.re-g w.re| ≤ (K:ℝ)*‖z-w‖ :=
    hh.trans (mul_le_mul_of_nonneg_left hr K.coe_nonneg)
  rw [dist_eq_norm,he]
  calc
    ‖(z-w) - ((g z.re-g w.re : ℝ) : ℂ)*Complex.I‖ ≤
        ‖z-w‖ + ‖((g z.re-g w.re : ℝ) : ℂ)*Complex.I‖ := norm_sub_le _ _
    _ = ‖z-w‖ + |g z.re-g w.re| := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ((1+K:ℝ≥0):ℝ)*dist z w := by
      rw [NNReal.coe_add,NNReal.coe_one,dist_eq_norm]
      nlinarith

/-- The inverse has the same explicit metric control. -/
theorem verticalGraphShear_symm_lipschitz {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    LipschitzWith (1+K) (verticalGraphShear g hg.continuous).symm := by
  have hneg : LipschitzWith K (fun x => -g x) := hg.neg
  have he : ((verticalGraphShear g hg.continuous).symm : ℂ → ℂ) =
      verticalGraphShear (fun x => -g x) hneg.continuous := by
    funext z
    apply Complex.ext
    · rfl
    · change z.im + g z.re = z.im - -g z.re
      simp
  rw [he]
  exact verticalGraphShear_lipschitz hneg

/-- Piecewise-linear height with left slope a and right slope b. -/
def twoRayHeight (a b x : ℝ) : ℝ := ((a+b)/2)*x + ((b-a)/2)*|x|

def twoRaySlopeBound (a b : ℝ) : ℝ≥0 := ‖(a+b)/2‖₊ + ‖(b-a)/2‖₊

theorem twoRayHeight_left (a b : ℝ) {x : ℝ} (hx : x ≤ 0) :
    twoRayHeight a b x = a*x := by
  rw [twoRayHeight,abs_of_nonpos hx]
  ring

theorem twoRayHeight_right (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    twoRayHeight a b x = b*x := by
  rw [twoRayHeight,abs_of_nonneg hx]
  ring

/-- No Lipschitz or regularity hypothesis on the corner is assumed: both
finite slopes give the following actual global Lipschitz bound. -/
theorem twoRayHeight_lipschitz (a b : ℝ) :
    LipschitzWith (twoRaySlopeBound a b) (twoRayHeight a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  have he : twoRayHeight a b x-twoRayHeight a b y =
      ((a+b)/2)*(x-y)+((b-a)/2)*(|x|-|y|) := by unfold twoRayHeight; ring
  rw [he]
  calc
    |((a+b)/2)*(x-y)+((b-a)/2)*(|x|-|y|)| ≤
        |((a+b)/2)*(x-y)|+|((b-a)/2)*(|x|-|y|)| := abs_add_le _ _
    _ = |(a+b)/2| * |x-y| + |(b-a)/2| * |(|x| - |y|)| := by rw [abs_mul,abs_mul]
    _ ≤ (twoRaySlopeBound a b : ℝ)*|x-y| := by
      have hh := abs_abs_sub_abs_le_abs_sub x y
      have hm := mul_le_mul_of_nonneg_left hh (abs_nonneg ((b-a)/2))
      simp only [twoRaySlopeBound,NNReal.coe_add,coe_nnnorm,Real.norm_eq_abs]
      nlinarith

/-- The actual chart for two rays expressed by finite left and right slopes. -/
def twoRayMetricChart (a b : ℝ) : ℂ ≃ₜ ℂ :=
  verticalGraphShear (twoRayHeight a b) (twoRayHeight_lipschitz a b).continuous

theorem twoRayMetricChart_lipschitz (a b : ℝ) :
    LipschitzWith (1+twoRaySlopeBound a b) (twoRayMetricChart a b) :=
  verticalGraphShear_lipschitz (twoRayHeight_lipschitz a b)

theorem twoRayMetricChart_symm_lipschitz (a b : ℝ) :
    LipschitzWith (1+twoRaySlopeBound a b) (twoRayMetricChart a b).symm :=
  verticalGraphShear_symm_lipschitz (twoRayHeight_lipschitz a b)

/-- The zero-height boundary is exactly the two actual rays, not an
abstractly chosen Jordan or Lipschitz boundary. -/
theorem twoRayMetricChart_axis (a b : ℝ) (z : ℂ) :
    (twoRayMetricChart a b z).im = 0 ↔
      (z.re ≤ 0 ∧ z.im = a*z.re) ∨ (0 ≤ z.re ∧ z.im = b*z.re) := by
  rw [twoRayMetricChart,verticalGraphShear_axis]
  by_cases hz : z.re ≤ 0
  · rw [twoRayHeight_left a b hz]
    constructor
    · exact fun h => Or.inl ⟨hz,h⟩
    · rintro (⟨_,h⟩ | ⟨h0,h⟩)
      · exact h
      · have he : z.re = 0 := le_antisymm hz h0
        simpa [he] using h
  · have hpos : 0 ≤ z.re := (lt_of_not_ge hz).le
    rw [twoRayHeight_right a b hpos]
    constructor
    · exact fun h => Or.inr ⟨hpos,h⟩
    · rintro (⟨h0,_⟩ | ⟨_,h⟩)
      · exact (hz h0).elim
      · exact h

theorem twoRayMetricChart_upper (a b : ℝ) (z : ℂ) :
    0 < (twoRayMetricChart a b z).im ↔ twoRayHeight a b z.re < z.im :=
  verticalGraphShear_upper _ _ _

/-- Both directions control actual parameterized variation, retaining
traversal multiplicity needed for the relative-boundary metric. -/
theorem twoRayMetricChart_variation {α : Type*} [LinearOrder α]
    (a b : ℝ) (γ : α → ℂ) (s : Set α) :
    eVariationOn (twoRayMetricChart a b ∘ γ) s ≤
      (1+twoRaySlopeBound a b : ℝ≥0) * eVariationOn γ s :=
  (twoRayMetricChart_lipschitz a b).lipschitzOnWith.comp_eVariationOn_le
    (t := univ) (fun _ _ => mem_univ _)

theorem twoRayMetricChart_symm_variation {α : Type*} [LinearOrder α]
    (a b : ℝ) (γ : α → ℂ) (s : Set α) :
    eVariationOn ((twoRayMetricChart a b).symm ∘ γ) s ≤
      (1+twoRaySlopeBound a b : ℝ≥0) * eVariationOn γ s :=
  (twoRayMetricChart_symm_lipschitz a b).lipschitzOnWith.comp_eVariationOn_le
    (t := univ) (fun _ _ => mem_univ _)

/-- The vertex itself is fixed by the actual chart. -/
theorem twoRayMetricChart_zero (a b : ℝ) : twoRayMetricChart a b 0 = 0 := by
  apply Complex.ext
  · rfl
  · change (0 : ℝ) - twoRayHeight a b 0 = 0
    simp [twoRayHeight]

end MCWDClassification
