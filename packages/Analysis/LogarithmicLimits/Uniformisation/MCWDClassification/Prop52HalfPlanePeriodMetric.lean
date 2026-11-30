module
public import MCWDClassification.CayleyTranslationCoordinates
public import RiemannDynamics.Hyperbolic.DiskModel.SchwarzPick

/-! Existing Schwarz--Pick and upper-half-plane distance APIs provide the
period comparison used for essential annular inclusions. -/
@[expose] public section
open Set Metric Complex
noncomputable section
namespace MCWDClassification
open RiemannDynamics

/-- The actual inverse Cayley coordinates preserve hyperbolic distance. -/
theorem hyperbolicDist_halfPlaneToCayley (z w : UpperHalfPlane) :
    hyperbolicDistDisk (halfPlaneToCayley z) (halfPlaneToCayley w) = dist z w := by
  have hz := halfPlaneToCayley_mem_ball z.im_pos
  have hw := halfPlaneToCayley_mem_ball w.im_pos
  rw [hyperbolicDistDisk_eq_upperHalfPlane_dist hz hw]
  congr 1
  · apply UpperHalfPlane.ext
    exact cayleyToHalfPlane_halfPlaneToCayley z.im_pos
  · apply UpperHalfPlane.ext
    exact cayleyToHalfPlane_halfPlaneToCayley w.im_pos

/-- Schwarz--Pick for an actual holomorphic upper-half-plane map, obtained
by conjugating the already checked disc Schwarz--Pick theorem. -/
theorem schwarzPick_halfPlane {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f translationHalfPlane)
    (hm : MapsTo f translationHalfPlane translationHalfPlane)
    (z w : UpperHalfPlane) :
    dist (UpperHalfPlane.mk (f z) (hm z.im_pos))
      (UpperHalfPlane.mk (f w) (hm w.im_pos)) ≤ dist z w := by
  let F : ℂ → ℂ := fun v => halfPlaneToCayley (f (cayleyToHalfPlane v))
  have hC : MapsTo cayleyToHalfPlane (ball (0 : ℂ) 1) translationHalfPlane :=
    fun _ hv => cayleyToHalfPlane_im_pos hv
  have hI : MapsTo halfPlaneToCayley translationHalfPlane (ball (0 : ℂ) 1) :=
    fun _ hv => halfPlaneToCayley_mem_ball hv
  have hFd : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    analyticOnNhd_halfPlaneToCayley.differentiableOn.comp
      (hf.comp analyticOnNhd_cayleyToHalfPlane.differentiableOn hC) (hm.comp hC)
  have hFm : MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hI.comp (hm.comp hC)
  have h := schwarzPick hFd hFm (halfPlaneToCayley_mem_ball z.im_pos)
    (halfPlaneToCayley_mem_ball w.im_pos)
  have he (v : UpperHalfPlane) : F (halfPlaneToCayley v) = halfPlaneToCayley (f v) := by
    dsimp only [F]
    rw [cayleyToHalfPlane_halfPlaneToCayley v.im_pos]
  rw [he z, he w, hyperbolicDist_halfPlaneToCayley z w] at h
  exact (hyperbolicDist_halfPlaneToCayley
    (UpperHalfPlane.mk (f z) (hm z.im_pos))
    (UpperHalfPlane.mk (f w) (hm w.im_pos))).symm ▸ h

/-- Positive dilation has at least its logarithmic displacement at every
point of the upper half-plane. This is exactly Mathlib's height bound. -/
theorem abs_log_dilation_le_halfPlane_dist (z w : UpperHalfPlane) (t : ℝ)
    (hscale : (w : ℂ) = (Real.exp t : ℂ) * z) : |t| ≤ dist z w := by
  have him : w.im = Real.exp t * z.im := by
    simpa only [UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] using congrArg Complex.im hscale
  have hlog : Real.log w.im = t + Real.log z.im := by
    rw [him, Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero, Real.log_exp]
  have h := UpperHalfPlane.dist_log_im_le z w
  have he : Real.log z.im - (t + Real.log z.im) = -t := by ring
  rw [hlog, Real.dist_eq, he, abs_neg] at h
  exact h

/-- On the imaginary axis the same logarithmic displacement is exact. -/
theorem halfPlane_dist_dilation_eq_on_axis (z w : UpperHalfPlane) (t : ℝ)
    (hz : z.re = 0) (hscale : (w : ℂ) = (Real.exp t : ℂ) * z) : dist z w = |t| := by
  have hre : z.re = w.re := by
    have hh := congrArg Complex.re hscale
    simp only [UpperHalfPlane.coe_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hz, mul_zero] at hh
    exact hz.trans hh.symm
  rw [UpperHalfPlane.dist_of_re_eq hre]
  have him : w.im = Real.exp t * z.im := by
    simpa only [UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] using congrArg Complex.im hscale
  rw [him, Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero, Real.log_exp, Real.dist_eq]
  have he : Real.log z.im - (t + Real.log z.im) = -t := by ring
  rw [he, abs_neg]

end MCWDClassification


