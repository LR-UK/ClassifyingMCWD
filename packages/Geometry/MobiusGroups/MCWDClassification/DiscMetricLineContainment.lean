module
public import MCWDClassification.DiscTriangleCollinearity

@[expose] public section
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Collinearity through a nonzero middle vector is transitive. -/
theorem complex_det_trans (a b c : ℂ) (hb : b ≠ 0)
    (hab : a.re * b.im - a.im * b.re = 0)
    (hbc : b.re * c.im - b.im * c.re = 0) : a.re * c.im - a.im * c.re = 0 := by
  by_cases hr : b.re = 0
  · have hi : b.im ≠ 0 := by
      intro hi
      apply hb
      exact Complex.ext hr hi
    have h : b.im * (a.re * c.im - a.im * c.re) = 0 := by
      linear_combination c.im * hab + a.im * hbc
    exact (mul_eq_zero.mp h).resolve_left hi
  · have h : b.re * (a.re * c.im - a.im * c.re) = 0 := by
      linear_combination c.re * hab + a.re * hbc
    exact (mul_eq_zero.mp h).resolve_left hr

/-- Opposite parameter signs in a distance-preserving real line through zero
force collinearity, by the actual hyperbolic triangle equality. -/
theorem disc_line_opposite_parameters_det (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) (s t : ℝ) (hs : s ≤ 0) (ht : 0 ≤ t) :
    (g s : ℂ).re * (g t : ℂ).im - (g s : ℂ).im * (g t : ℂ).re = 0 := by
  apply disc_triangle_through_zero_det
  rw [← hzero, hg, hg, hg]
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [abs_of_nonpos (by linarith : s - t ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ 0 - s), abs_of_nonpos (by linarith : 0 - t ≤ 0)]
  ring

/-- A complete distance-preserving real line through zero has all its points
on the Euclidean line determined by its parameter-one point. -/
theorem disc_line_all_parameters_det (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) (t : ℝ) :
    (g 1 : ℂ).re * (g t : ℂ).im - (g 1 : ℂ).im * (g t : ℂ).re = 0 := by
  by_cases ht : t ≤ 0
  · have h := disc_line_opposite_parameters_det g hg hzero t 1 ht (by norm_num)
    linarith
  · have hm : (g (-1) : ℂ) ≠ 0 := by
      intro hm
      have h := hg (-1) 0
      rw [hm, hzero, RiemannDynamics.hyperbolicDistDisk_self] at h
      norm_num [Real.dist_eq] at h
    apply complex_det_trans (g 1) (g (-1)) (g t) hm
    · have h := disc_line_opposite_parameters_det g hg hzero (-1) 1 (by norm_num) (by norm_num)
      linarith
    · exact disc_line_opposite_parameters_det g hg hzero (-1) t (by norm_num) (le_of_not_ge ht)

/-- Vanishing planar determinant gives an actual real scalar multiple. -/
theorem complex_eq_real_mul_of_det (w z : ℂ) (hw : w ≠ 0)
    (hdet : w.re * z.im - w.im * z.re = 0) : ∃ s : ℝ, z = (s : ℂ) * w := by
  have hi : (z / w).im = 0 := by
    rw [Complex.div_im]
    have hnum : z.im * w.re - z.re * w.im = 0 := by nlinarith [hdet]
    rw [← sub_div, hnum]
    simp
  have hr : (((z / w).re : ℝ) : ℂ) = z / w := by
    apply Complex.ext <;> simp [hi]
  refine ⟨(z / w).re, ?_⟩
  rw [hr, div_mul_cancel₀ _ hw]

/-- The metric parametrisation lies on one real line, with no geometric
classification premise added to the hypotheses. -/
theorem disc_line_real_multiples (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) : ∀ t, ∃ s : ℝ, (g t : ℂ) = (s : ℂ) * (g 1 : ℂ) := by
  have h1 : (g 1 : ℂ) ≠ 0 := by
    intro h1
    have h := hg 1 0
    rw [h1, hzero, RiemannDynamics.hyperbolicDistDisk_self] at h
    norm_num [Real.dist_eq] at h
  intro t
  exact complex_eq_real_mul_of_det (g 1) (g t) h1 (disc_line_all_parameters_det g hg hzero t)

end MCWDClassification
