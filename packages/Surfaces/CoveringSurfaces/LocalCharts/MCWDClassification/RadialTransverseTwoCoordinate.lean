module
public import MCWDClassification.TransverseTwoFunctionChart
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- The ACTUAL analytic arc coordinate and nonzero radial derivative construct
an ambient real chart with first coordinate Re(e z) and second coordinate
norm(z)^2-R^2. Squaring avoids any artificial smoothness assumption on norm;
R>0 and transversality prove the required triangular determinant is nonzero. -/
theorem exists_radial_transverse_two_coordinate
    (e : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (t R : ℝ)
    (hp : p ∈ e.source) (hei : AnalyticOnNhd ℂ e.symm e.target)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hR : 0 < R) (hpR : p ∈ sphere (0 : ℂ) R)
    (hψ : DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ,
      p ∈ q.source ∧ q.source ⊆ e.source ∧ q p = 0 ∧
      ∀ w ∈ q.source, (q w).re = (e w).re ∧ (q w).im = ‖w‖^2-R^2 := by
  let w0 := (t : ℂ)*Complex.I
  let g : ℂ → ℝ := fun w => ‖e.symm w‖^2-R^2
  have hept : e p = w0 := by rw [←hpt]; exact e.right_inv ht
  have hpNorm : ‖p‖ = R := by simpa only [mem_sphere,dist_zero_right] using hpR
  have heStrict : HasStrictFDerivAt e.symm (fderiv ℝ e.symm w0) w0 :=
    ((hei w0 ht).restrictScalars (𝕜 := ℝ)).hasStrictFDerivAt
  let g' : ℂ →L[ℝ] ℝ := (2 • innerSL ℝ (e.symm w0)).comp (fderiv ℝ e.symm w0)
  have hg : HasStrictFDerivAt g g' w0 :=
    ((hasStrictFDerivAt_norm_sq (e.symm w0)).comp w0 heStrict).sub_const (R^2)
  have hnorm : DifferentiableAt ℝ (fun s : ℝ => ‖e.symm ((s : ℂ)*Complex.I)‖) t := by
    simpa only [dist_zero_right] using hψ
  have hnormD : deriv (fun s : ℝ => ‖e.symm ((s : ℂ)*Complex.I)‖) t ≠ 0 := by
    simpa only [dist_zero_right] using hd
  have hline : HasDerivAt (fun s : ℝ => (s : ℂ)*Complex.I) Complex.I t := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t hline
  have hsquare : HasDerivAt (fun s : ℝ => ‖e.symm ((s : ℂ)*Complex.I)‖^2-R^2)
      (2*‖p‖*deriv (fun s : ℝ => ‖e.symm ((s : ℂ)*Complex.I)‖) t) t := by
    simpa [hpt] using (hnorm.hasDerivAt.pow 2).sub_const (R^2)
  have htrans : g' Complex.I ≠ 0 := by
    have heq : g' Complex.I = 2*‖p‖*deriv (fun s : ℝ => ‖e.symm ((s : ℂ)*Complex.I)‖) t :=
      hcomp.unique hsquare
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hpNorm ▸ hR.ne')) hnormD
  obtain ⟨d,hd0,hdf⟩ := exists_transverse_two_function_chart g w0 g' hg htrans
  let q := e.trans d
  have heq (w : ℂ) : q w = (⟨(e w).re,g (e w)⟩ : ℂ) := congrFun hdf (e w)
  refine ⟨q,⟨hp,by change e p ∈ d.source; rw [hept]; exact hd0⟩,fun _ hw => hw.1,?_,?_⟩
  · rw [heq]
    apply Complex.ext
    · simp only [hept,w0,Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,
        Complex.ofReal_im,Complex.I_im,zero_mul,sub_zero,Complex.zero_re]
    · change g (e p) = 0
      simp only [g,e.left_inv hp,hpNorm,sub_self]
  · intro w hw
    rw [heq]
    exact ⟨rfl,by change g (e w) = ‖w‖^2-R^2; simp only [g,e.left_inv hw.1]⟩

end MCWDClassification

