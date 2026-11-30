module
public import MCWDClassification.Prop52ParabolicNormalizedLogLimit

@[expose] public section
open Set Function Filter Topology Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Include parabolic finite stages by the exact scale0 value. The same
Mathlib remainder estimate controls all nonnegative coalescence scales. -/
theorem prop52_zero_extended_scaled_log_tendstoLocallyUniformly
    (ε : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 ≤ ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) => if ε n = 0 then z else
        Complex.log (1 + (ε n : ℂ) * z) / (ε n : ℂ)) id atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hs : Tendsto (fun n => ε n * R) atTop (𝓝 0) := by simpa using ht.mul_const R
  have he : Tendsto (fun n => ε n * R ^ 2) atTop (𝓝 0) := by simpa using ht.mul_const (R ^ 2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hpos, hs.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    he.eventually (isOpen_Iio.mem_nhds hδ)] with n hn hns hne
  intro z hz
  by_cases heps : ε n = 0
  · simpa only [ite_eq_left heps, id_eq, dist_self] using hδ
  · have hnpos : 0 < ε n := lt_of_le_of_ne hn (Ne.symm heps)
    have hzn : ‖z‖ ≤ R := hbound z hz
    have hhalf : ‖(ε n : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnpos]
      nlinarith
    simp only [ite_eq_right heps, id_eq]
    rw [dist_eq_norm, norm_sub_rev]
    have hzsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
    exact lt_of_le_of_lt ((prop52_scaled_log_error_bound (ε n) hnpos z hhalf).trans
      (mul_le_mul_of_nonneg_left hzsq hn)) hne

/-- The normalized logarithmic strip formula and its exact half-plane
scale0 value form one converging family. This permits the actual mixture
of hyperbolic and parabolic finite stages in a parabolic retained limit. -/
theorem prop52_zero_extended_normalized_log_tendstoLocallyUniformly
    (ε : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 ≤ ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) => if ε n = 0 then z - Complex.I else
        (Complex.log (1 + (ε n : ℂ) * z) - Complex.log (1 + (ε n : ℂ) * Complex.I)) /
          ((Complex.log (1 + (ε n : ℂ) * Complex.I)).im : ℂ))
      (fun z => z - Complex.I) atTop := by
  let L (n : ℕ) (z : ℂ) := if ε n = 0 then z else
    Complex.log (1 + (ε n : ℂ) * z) / (ε n : ℂ)
  have hL := prop52_zero_extended_scaled_log_tendstoLocallyUniformly ε hpos ht
  have hI : Tendsto (fun n => L n Complex.I) atTop (𝓝 Complex.I) :=
    hL.tendstoLocallyUniformlyOn.tendsto_at (show Complex.I ∈ (univ : Set ℂ) from mem_univ _)
  have hconstI : TendstoLocallyUniformly (fun n (_ : ℂ) => L n Complex.I)
      (fun _ => Complex.I) atTop := hI.tendstoUniformly_const.tendstoLocallyUniformly
  have hdenR : Tendsto (fun n => (L n Complex.I).im) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, Complex.I_im] using Complex.continuous_im.continuousAt.tendsto.comp hI
  have hdenC : Tendsto (fun n => ((L n Complex.I).im : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp hdenR
  have hconstD : TendstoLocallyUniformly (fun n (_ : ℂ) => ((L n Complex.I).im : ℂ))
      (fun _ => (1 : ℂ)) atTop := hdenC.tendstoUniformly_const.tendstoLocallyUniformly
  have hdiv := (hL.sub hconstI).div₀ hconstD
    (continuous_id.sub continuous_const) continuous_const (fun _ => one_ne_zero)
  change TendstoLocallyUniformly
    (fun n z => (L n z - L n Complex.I) / ((L n Complex.I).im : ℂ))
    (fun z => (z - Complex.I) / (1 : ℂ)) atTop at hdiv
  have hdiv' := hdiv.congr_right (fun z => div_one (z - Complex.I))
  apply hdiv'.congr
  intro n z
  by_cases heps : ε n = 0
  · simp only [L, ite_eq_left heps, Complex.I_im, Complex.ofReal_one, div_one]
  · simp only [L, ite_eq_right heps]
    rw [Complex.div_ofReal_im, Complex.ofReal_div, ← sub_div,
      div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr heps)]

end MCWDClassification
