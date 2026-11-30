module
public import MCWDClassification.BolschLengthAreaSubsequence

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace MCWDClassification

/-- The source two-point area-increment inequality implies its a.e.
derivative inequality. This uses monotone a.e. differentiation and the
Lebesgue differentiation theorem, without assuming absolute continuity
of the moving-domain area itself. -/
theorem bolsch_density_le_area_derivative_of_increments {I q : ℝ → ℝ}
    (hI : Monotone I) (hq : LocallyIntegrable q volume) (a : ℝ)
    (hincr : ∀ x y : ℝ, a ≤ x → x ≤ y → (∫ t in x..y, q t) ≤ I y - I x) :
    ∀ᵐ t : ℝ, a ≤ t → q t ≤ deriv I t := by
  let Q : ℝ → ℝ := fun r => ∫ t in a..r, q t
  let G : ℝ → ℝ := fun r => I r - Q r
  have hqi (x y : ℝ) : IntervalIntegrable q volume x y :=
    (hq.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hG : MonotoneOn G (Ici a) := by
    intro x hx y _ hxy
    have hb := hincr x y hx hxy
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hqi a x) (hqi x y)
    dsimp [G, Q]
    linarith
  filter_upwards [hI.ae_differentiableAt, LocallyIntegrable.ae_hasDerivAt_integral hq,
    volume.ae_ne a] with t htI htQ htne ht
  have hat : a < t := lt_of_le_of_ne ht (Ne.symm htne)
  have hd : HasDerivAt G (deriv I t - q t) t :=
    htI.hasDerivAt.sub (htQ a)
  have hg : 0 ≤ derivWithin G (Ici a) t := hG.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat), hd.deriv] at hg
  linarith

/-- The precise a.e. squared-length/area-derivative estimate required by
Bolsch's length/area subsequence follows from the polar boundary-density
estimate and the actual moving-region increment inequality. -/
theorem bolsch_squared_length_derivative_of_increments {I L q : ℝ → ℝ}
    (hI : Monotone I) (hq : LocallyIntegrable q volume) {a : ℝ} (ha : 0 ≤ a)
    (hincr : ∀ x y : ℝ, a ≤ x → x ≤ y → (∫ t in x..y, q t) ≤ I y - I x)
    (hL : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * q t) :
    ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv I t := by
  filter_upwards [hL, bolsch_density_le_area_derivative_of_increments hI hq a hincr]
    with t htL htq ht
  exact (htL ht).trans (mul_le_mul_of_nonneg_left (htq ht)
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (ha.trans ht)))

/-- Complete calculus assembly of Bolsch's regularly exhaustible-radius
conclusion from two-point area increments and polar Cauchy--Schwarz. All
geometric inputs remain explicit, so this does not assume the target
length/area subsequence as a field of an exhaustion. -/
theorem bolsch_length_area_subsequence_of_increments {I L q : ℝ → ℝ}
    (hI : Monotone I) (hq : LocallyIntegrable q volume) {a : ℝ}
    (ha : 0 < a) (hIa : 0 < I a) (hL : ∀ r ≥ a, 0 ≤ L r)
    (hincr : ∀ x y : ℝ, a ≤ x → x ≤ y → (∫ t in x..y, q t) ≤ I y - I x)
    (hpolar : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * q t)
    (N : Set ℝ) (hN : volume N = 0) :
    ∃ r : ℕ → ℝ, (∀ n, a ≤ r n ∧ r n ∉ N) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n => L (r n) / I (r n)) atTop (𝓝 0) := by
  exact bolsch_length_area_ratio_subsequence_avoiding_null hI ha hIa hL
    (bolsch_squared_length_derivative_of_increments hI hq ha.le hincr hpolar) N hN

end MCWDClassification
