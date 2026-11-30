module
public import RiemannDynamics.Hyperbolic.DiskModel.DiskMetric
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set Metric
namespace MCWDClassification

/-- Real-diameter specialisation of the standard disc distance.
Source: Lemma 3.1, main_v13.tex lines 531–534. -/
theorem lemma_3_1 {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w < 1) :
    RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) =
      Real.log ((1 + w) / (1 - w) * ((1 - z) / (1 + z))) := by
  have hz1 : z < 1 := lt_of_le_of_lt hzw hw
  have hw0 : 0 ≤ w := hz.trans hzw
  have hzD : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, Complex.norm_real, abs_of_nonneg hz] using hz1
  have hwD : (w : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, Complex.norm_real, abs_of_nonneg hw0] using hw
  have cayley_real (x : ℝ) (hx : x < 1) :
      RiemannDynamics.cayleyToHalfPlane (x : ℂ) =
        ((1 + x) / (1 - x) : ℝ) * Complex.I := by
    unfold RiemannDynamics.cayleyToHalfPlane
    push_cast
    ring
  have im_z : (RiemannDynamics.diskToHalfPlane hzD).im = (1 + z) / (1 - z) := by
    change (RiemannDynamics.cayleyToHalfPlane (z : ℂ)).im = _
    rw [cayley_real z hz1]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  have im_w : (RiemannDynamics.diskToHalfPlane hwD).im = (1 + w) / (1 - w) := by
    change (RiemannDynamics.cayleyToHalfPlane (w : ℂ)).im = _
    rw [cayley_real w hw]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  have re_eq : (RiemannDynamics.diskToHalfPlane hzD).re =
      (RiemannDynamics.diskToHalfPlane hwD).re := by
    change (RiemannDynamics.cayleyToHalfPlane (z : ℂ)).re =
      (RiemannDynamics.cayleyToHalfPlane (w : ℂ)).re
    rw [cayley_real z hz1, cayley_real w hw]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero]
  have pz : 0 < (1 + z) / (1 - z) := div_pos (by linarith) (by linarith)
  have pw : 0 < (1 + w) / (1 - w) := div_pos (by linarith) (by linarith)
  have hratio : (1 + z) / (1 - z) ≤ (1 + w) / (1 - w) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  rw [RiemannDynamics.hyperbolicDistDisk_eq_upperHalfPlane_dist hzD hwD,
    UpperHalfPlane.dist_of_re_eq re_eq, im_z, im_w, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log pz hratio))]
  rw [neg_sub, ← Real.log_div pw.ne' pz.ne']
  congr 1
  field_simp

/-- The real-variable estimate used in the proof of Lemma 3.2, lines 561–568.
This is a supporting lemma, not the surface theorem: the analytic
Schwarz–Pick distortion estimate remains a separate obligation. -/
theorem distortion_defect_upper {a b D : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hD : 0 ≤ D)
    (hbound : RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ D) :
    1 - a ≤ Real.exp D * (1 - b) := by
  by_cases hab : a ≤ b
  · have hpa : 0 < 1 + a := by linarith
    have hpmb : 0 < 1 - b := by linarith
    have hpma : 0 < 1 - a := by linarith
    have hpb : 0 < 1 + b := by linarith
    have hratio : 0 < (1 + b) / (1 - b) * ((1 - a) / (1 + a)) :=
      mul_pos (div_pos hpb hpmb) (div_pos hpma hpa)
    have he := congrArg Real.exp (lemma_3_1 ha hab hb1)
    rw [Real.exp_log hratio] at he
    have hfactor : 1 ≤ (1 + b) / (1 + a) :=
      (le_div_iff₀ hpa).2 (by linarith)
    calc
      1 - a ≤ ((1 + b) / (1 + a)) * (1 - a) := by
        nlinarith
      _ = Real.exp (RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)) *
          (1 - b) := by
        rw [he]
        field_simp
      _ ≤ Real.exp D * (1 - b) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound) hpmb.le
  · have hfactor : 1 ≤ Real.exp D := by simpa using Real.exp_le_exp.mpr hD
    have hba : b ≤ a := le_of_not_ge hab
    nlinarith [sub_nonneg.mpr hb1.le]

/-- Two-sided real-variable conclusion for the Lemma 3.2 proof.
The supplied disc-distance bound is the separate analytic input; this lemma
is not a replacement for proving that input for hyperbolic distortions. -/
theorem distortion_defect_bounds {a b D : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hD : 0 ≤ D)
    (hbound : RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ D) :
    Real.exp (-D) * (1 - b) ≤ 1 - a ∧ 1 - a ≤ Real.exp D * (1 - b) := by
  refine ⟨?_, distortion_defect_upper ha ha1 hb hb1 hD hbound⟩
  have hreverse : RiemannDynamics.hyperbolicDistDisk (b : ℂ) (a : ℂ) ≤ D := by
    simpa only [RiemannDynamics.hyperbolicDistDisk_comm] using hbound
  have h := mul_le_mul_of_nonneg_left
    (distortion_defect_upper hb hb1 ha ha1 hD hreverse) (Real.exp_pos (-D)).le
  have hcancel : Real.exp (-D) * Real.exp D = 1 := by
    rw [← Real.exp_add]
    simp
  simpa only [← mul_assoc, hcancel, one_mul] using h

end MCWDClassification
