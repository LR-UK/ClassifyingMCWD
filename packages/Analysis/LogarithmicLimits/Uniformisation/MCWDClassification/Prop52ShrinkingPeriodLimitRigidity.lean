module
public import MCWDClassification.Prop52ActualNegativeKernelExclusion
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A shrinking exact integral period identifies every holomorphic cover
limit. Integer multiples approximate each real shift; the analytic identity
theorem then identifies the full limit, without assuming derivative limits. -/
theorem prop52_limit_linear_of_shrinking_integer_period
    (S : Set ℂ) (hS : IsPreconnected S) (hreal : ∀ r : ℝ, (r : ℂ) ∈ S)
    (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ) (t : ℕ → ℝ) (j : ℤ)
    (ht : Tendsto t atTop (𝓝 0)) (htpos : ∀ᶠ n in atTop, 0 < t n)
    (hf0 : ∀ᶠ n in atTop, f n 0 = 0)
    (hper : ∀ᶠ n in atTop, ∀ r : ℝ,
      f n ((r+t n : ℝ) : ℂ) = f n (r : ℂ)+(j : ℂ)*(t n : ℂ))
    (hconv : TendstoLocallyUniformlyOn f F atTop S) (hF : AnalyticOnNhd ℂ F S) :
    EqOn F (fun z : ℂ => (j : ℂ)*z) S := by
  classical
  have hFreals (r : ℝ) : F (r : ℂ) = (j : ℂ)*(r : ℂ) := by
    let k : ℕ → ℤ := fun n => if h : 0 < t n then
      (existsUnique_sub_zsmul_mem_Ico h r 0).exists.choose else 0
    have hk : ∀ᶠ n in atTop, 0 ≤ r-k n • t n ∧ r-k n • t n < t n := by
      filter_upwards [htpos] with n hn
      simpa only [k, dite_eq_left hn, zero_add, mem_Ico] using
        (existsUnique_sub_zsmul_mem_Ico hn r 0).exists.choose_spec
    have hkt : Tendsto (fun n => k n • t n) atTop (𝓝 r) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hk, ht.eventually (gt_mem_nhds hε)] with n hn htε
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hn.1])]
      linarith [hn.2]
    have hktC : Tendsto (fun n => ((k n • t n : ℝ) : ℂ)) atTop (𝓝 (r : ℂ)) :=
      (Complex.continuous_ofReal.tendsto r).comp hkt
    have hwithin : Tendsto (fun n => ((k n • t n : ℝ) : ℂ)) atTop (𝓝[S] (r : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hktC, .of_forall fun n => hreal _⟩
    have hactual := hconv.tendsto_comp (hF _ (hreal r)).continuousAt.continuousWithinAt (hreal r) hwithin
    have heq : ∀ᶠ n in atTop,
        f n ((k n • t n : ℝ) : ℂ) = (j : ℂ)*((k n • t n : ℝ) : ℂ) := by
      filter_upwards [hf0,hper] with n hn0 hnp
      have hp : Periodic (fun s : ℝ => f n (s : ℂ)-(j : ℂ)*(s : ℂ)) (t n) := by
        intro s
        change f n ((s+t n : ℝ) : ℂ)-(j : ℂ)*((s+t n : ℝ) : ℂ) =
          f n (s : ℂ)-(j : ℂ)*(s : ℂ)
        rw [hnp, Complex.ofReal_add]
        ring
      have he := hp.zsmul_eq (k n)
      simpa only [hn0, Complex.ofReal_zero, mul_zero, sub_zero] using
        (show f n ((k n • t n : ℝ) : ℂ)-(j : ℂ)*((k n • t n : ℝ) : ℂ) = 0 by
          simpa only [hn0, Complex.ofReal_zero, mul_zero, sub_self] using he) |> sub_eq_zero.mp
    exact tendsto_nhds_unique hactual
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (j : ℂ)) atTop (𝓝 (j : ℂ))).mul hktC).congr' (heq.mono (fun _ h => h.symm)))
  have h0 : (0 : ℂ) ∈ S := by simpa only [Complex.ofReal_zero] using hreal 0
  apply hF.eqOn_of_preconnected_of_mem_closure (analyticOnNhd_const.mul analyticOnNhd_id) hS h0
  let a : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hat : Tendsto a atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_div_atTop 1
  have haC : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hat
  apply mem_closure_of_tendsto haC
  exact .of_forall fun n => ⟨hFreals (a n), by
    simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
    exact div_ne_zero one_ne_zero (by dsimp [a]; positivity)⟩
end MCWDClassification

