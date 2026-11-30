module
public import MCWDClassification.Prop52ParabolicLogarithmLimit

@[expose] public section
open Set Function Filter Topology Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The reused logarithm remainder bound gives local uniform convergence
on the entire plane, through uniform control on each bounded compact set. -/
theorem prop52_scaled_log_tendstoLocallyUniformly
    (ε : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) => Complex.log (1 + (ε n : ℂ) * z) / (ε n : ℂ)) id atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  exact (prop52_scaled_log_tendstoUniformlyOn_closedBall ε hpos ht R hR).mono
    (fun z hz => mem_closedBall_zero_iff.mpr (hbound z hz))

/-- The actual origin/lower-height normalization of logarithmic strip
coordinates converges to the Cayley half-plane normalization as its
positive coalescence scale tends to0. No coordinate convergence is an input. -/
theorem prop52_normalized_coalescing_log_tendstoLocallyUniformly
    (ε : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) =>
        (Complex.log (1 + (ε n : ℂ) * z) - Complex.log (1 + (ε n : ℂ) * Complex.I)) /
          ((Complex.log (1 + (ε n : ℂ) * Complex.I)).im : ℂ))
      (fun z => z - Complex.I) atTop := by
  let L (n : ℕ) (z : ℂ) := Complex.log (1 + (ε n : ℂ) * z) / (ε n : ℂ)
  have hL := prop52_scaled_log_tendstoLocallyUniformly ε hpos ht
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
  apply hdiv'.congr_inseparable
  filter_upwards [hpos] with n hn
  intro z
  apply Inseparable.of_eq
  dsimp [L]
  rw [Complex.div_ofReal_im, Complex.ofReal_div, ← sub_div,
    div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hn.ne')]

end MCWDClassification
