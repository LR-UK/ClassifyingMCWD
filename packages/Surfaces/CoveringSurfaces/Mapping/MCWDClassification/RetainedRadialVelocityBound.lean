/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
Authors: Chris Birkbeck

The first proof below is retained verbatim, apart from its public name and
namespace, from TauCeti/Analysis/Contour/Crossing/Monotonicity.lean.
The second exposes the positive derivative estimate already used internally
by that source's radial-monotonicity proof. See the accompanying audit.
-/
module
public import MCWDClassification.AnalyticHalfBranchRadialMonotonicity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem retained_abs_inner_chord_deriv_sub_le {γ : ℝ → F} {t₀ : ℝ} {s : F} (h_at : γ t₀ = s)
    {L : F} (hL : L ≠ 0) {u : Set ℝ} (h_deriv : HasDerivWithinAt γ L u t₀)
    (hL_tendsto : Tendsto (deriv γ) (𝓝[u] t₀) (𝓝 L)) :
    ∀ᶠ t in 𝓝[u] t₀,
      |inner ℝ (γ t - s) (deriv γ t) - (t - t₀) * ‖L‖ ^ 2| ≤ |t - t₀| * ‖L‖ ^ 2 / 2 := by
  have hr := hasDerivWithinAt_iff_isLittleO.mp h_deriv
  set η : ℝ := ‖L‖ / 8 with hη_def
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have h_deriv_close : ∀ᶠ t in 𝓝[u] t₀, ‖deriv γ t - L‖ < η := by
    filter_upwards [(Metric.tendsto_nhds.mp hL_tendsto) η hη_pos] with t ht
    rwa [dist_eq_norm] at ht
  filter_upwards [hr.def hη_pos, h_deriv_close] with t h_chord_t h_dclose_t
  set R : F := γ t - γ t₀ - (t - t₀) • L with hR_def
  set D : F := deriv γ t - L with hD_def
  have hR_norm : ‖R‖ ≤ η * |t - t₀| := by rwa [Real.norm_eq_abs] at h_chord_t
  have hD_norm : ‖D‖ ≤ η := le_of_lt h_dclose_t
  have h_err_LD : |inner ℝ L D| ≤ ‖L‖ * η :=
    (abs_real_inner_le_norm L D).trans
      (mul_le_mul_of_nonneg_left hD_norm (norm_nonneg _))
  have h_err_RL : |inner ℝ R L| ≤ η * |t - t₀| * ‖L‖ :=
    (abs_real_inner_le_norm R L).trans
      (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _))
  have h_err_RD : |inner ℝ R D| ≤ η * |t - t₀| * η :=
    (abs_real_inner_le_norm R D).trans
      (mul_le_mul hR_norm hD_norm (norm_nonneg _) (by positivity))
  have h_err_tLD : |(t - t₀) * inner ℝ L D| ≤ |t - t₀| * (‖L‖ * η) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h_err_LD (abs_nonneg _)
  have h_expand : inner ℝ (γ t - s) (deriv γ t) - (t - t₀) * ‖L‖ ^ 2 =
      (t - t₀) * inner ℝ L D + inner ℝ R L + inner ℝ R D := by
    rw [show γ t - s = (t - t₀) • L + R by rw [hR_def, h_at]; abel,
      show deriv γ t = L + D by rw [hD_def]; abel,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have h_eta_bound : 2 * η * ‖L‖ + η ^ 2 ≤ ‖L‖ ^ 2 / 2 := by
    rw [hη_def]
    nlinarith [hL_pos]
  rw [h_expand]
  calc |(t - t₀) * inner ℝ L D + inner ℝ R L + inner ℝ R D|
      ≤ |(t - t₀) * inner ℝ L D| + |inner ℝ R L| + |inner ℝ R D| := abs_add_three _ _ _
    _ ≤ |t - t₀| * (‖L‖ * η) + η * |t - t₀| * ‖L‖ + η * |t - t₀| * η := by gcongr
    _ ≤ |t - t₀| * ‖L‖ ^ 2 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h_eta_bound (abs_nonneg (t - t₀))]

/-- Retain the quantitative radial estimate from the source proof, rather
than attempting to infer a positive derivative from strict monotonicity. -/
theorem analytic_branch_positive_radial_window
    {γ : ℝ → ℂ} {t₀ : ℝ} (hγ : AnalyticAt ℝ γ t₀) (hd : deriv γ t₀ ≠ 0)
    {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ,0 < r ∧ r ≤ b ∧ AnalyticOnNhd ℝ γ (Icc t₀ (t₀+r)) ∧
      StrictMonoOn (fun t => ‖γ t-γ t₀‖) (Icc t₀ (t₀+r)) ∧
      ∀ t ∈ Ioc t₀ (t₀+r),
        (t-t₀)*‖deriv γ t₀‖^2 ≤ deriv (fun u => ‖γ u-γ t₀‖^2) t ∧
        0 < deriv (fun u => ‖γ u-γ t₀‖^2) t := by
  have hdiff : ∀ᶠ t in 𝓝[>] t₀,DifferentiableAt ℝ γ t :=
    (hγ.eventually_analyticAt.mono (fun _ h => h.differentiableAt)).filter_mono nhdsWithin_le_nhds
  have hbound := retained_abs_inner_chord_deriv_sub_le (γ := γ) rfl hd
    (hγ.differentiableAt.hasDerivAt.hasDerivWithinAt (s := Ioi t₀))
    (hγ.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ t in 𝓝[>] t₀,DifferentiableAt ℝ γ t ∧
      (t-t₀)*‖deriv γ t₀‖^2 ≤ 2*inner ℝ (γ t-γ t₀) (deriv γ t) := by
    filter_upwards [hdiff,hbound,self_mem_nhdsWithin] with t hdt hbt ht
    rw [abs_of_pos (sub_pos.mpr ht)] at hbt
    exact ⟨hdt,by linarith [(abs_le.mp hbt).1]⟩
  obtain ⟨c,hc,hcv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  obtain ⟨r₀,hr₀,hm⟩ := TauCeti.Contour.exists_strictMonoOn_norm_sub_right
    (γ := γ) (t₀ := t₀) rfl hd
    (hγ.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hγ.continuousAt hdiff
  obtain ⟨ε,hε,hεa⟩ := Metric.mem_nhds_iff.mp hγ.eventually_analyticAt
  let r := min r₀ (min (c-t₀) (min (ε/2) b))
  have hr : 0 < r := lt_min hr₀ (lt_min (sub_pos.mpr hc) (lt_min (half_pos hε) hb))
  have hr₀le : r ≤ r₀ := min_le_left _ _
  have hrc : r ≤ c-t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r < ε := ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))).trans_lt (half_lt_self hε)
  have hrb : r ≤ b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,hr,hrb,?_,hm.mono (Icc_subset_Icc_right (by linarith)),?_⟩
  · intro t ht
    apply hεa
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (show t-t₀ ≤ r by linarith [ht.2]).trans_lt hrε
  · intro t ht
    have htc : t ∈ Ioc t₀ c := ⟨ht.1,by linarith [ht.2]⟩
    have hh : HasDerivAt γ (deriv γ t) t := (hcv htc).1.hasDerivAt
    have hder : HasDerivAt (fun u => ‖γ u-γ t₀‖^2)
        (2*inner ℝ (γ t-γ t₀) (deriv γ t)) t := HasDerivAt.norm_sq (HasDerivAt.sub_const (γ t₀) hh)
    rw [hder.deriv]
    refine ⟨(hcv htc).2,lt_of_lt_of_le ?_ (hcv htc).2⟩
    exact mul_pos (sub_pos.mpr ht.1) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))
end MCWDClassification
