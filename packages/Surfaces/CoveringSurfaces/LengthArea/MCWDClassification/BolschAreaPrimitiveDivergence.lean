module
public import MCWDClassification.BolschMonotoneAreaPrimitive
public import MCWDClassification.BolschLogarithmicContradiction

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace MCWDClassification

/-- Global a.e. differentiation of Bolsch's fixed-anchor primitive, obtained
from local integrability of the derivative of a monotone area function. -/
theorem bolsch_derivative_primitive_ae_hasDerivAt_global {I : ℝ → ℝ}
    (hI : Monotone I) (R : ℝ) :
    ∀ᵐ x : ℝ, HasDerivAt (fun r => ∫ t in R..r, deriv I t) (deriv I x) x := by
  have hi : LocallyIntegrable (deriv I) volume := by
    intro x
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
      (hI.monotoneOn _).intervalIntegrable_deriv
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi] with x hx
  exact hx R

/-- The logarithmically divergent lower integral on printed p550 of Bolsch.
The area need only be monotone, not absolutely continuous. -/
theorem bolsch_derivative_integral_log_lower_bound {I : ℝ → ℝ} (hI : Monotone I)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlower : ∀ᵐ t : ℝ, a ≤ t → c / t ≤ deriv I t) :
    c * Real.log (b / a) ≤ ∫ t in a..b, deriv I t := by
  have hi : IntervalIntegrable (fun t : ℝ => c / t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro t ht
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    exact (lt_of_lt_of_le ha ht'.1).ne'
  have hj : IntervalIntegrable (deriv I) volume a b :=
    (hI.monotoneOn _).intervalIntegrable_deriv
  have hl : ∀ᵐ t ∂volume.restrict (Icc a b), c / t ≤ deriv I t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hlower] with t ht hmem
    exact ht hmem.1
  have hle := intervalIntegral.integral_mono_ae_restrict hab hi hj hl
  have heq : (∫ t in a..b, c / t) = c * Real.log (b / a) := by
    calc
      _ = c * ∫ t in a..b, 1 / t := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        ring
      _ = _ := by rw [integral_one_div_of_pos ha (ha.trans_le hab)]
  rwa [heq] at hle

/-- Divergence of the SAME fixed-original-anchor primitive in Bolsch's proof.
The differential lower bound may start at a later cutoff `a`; the primitive
is not redefined there. -/
theorem bolsch_derivative_primitive_tendsto_atTop {I : ℝ → ℝ} (hI : Monotone I)
    (R : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hlower : ∀ᵐ t : ℝ, a ≤ t → c / t ≤ deriv I t) :
    Tendsto (fun r => ∫ t in R..r, deriv I t) atTop atTop := by
  have hd : Tendsto (fun r : ℝ => r / a) atTop atTop := tendsto_id.atTop_div_const ha
  have hlog : Tendsto (fun r : ℝ => c * Real.log (r / a)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hd).const_mul_atTop hc
  have hsum := tendsto_atTop_add_const_right atTop
    (∫ t in R..a, deriv I t) hlog
  apply tendsto_atTop_mono' atTop ?_ hsum
  filter_upwards [eventually_ge_atTop a] with r hr
  have hl := bolsch_derivative_integral_log_lower_bound hI ha hr hlower
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hI.monotoneOn (uIcc R a)).intervalIntegrable_deriv
    (hI.monotoneOn (uIcc a r)).intervalIntegrable_deriv
  linarith

/-- The squared-length estimate and a positive eventual lower bound for
length give the logarithmic area-derivative lower bound used by Bolsch. -/
theorem bolsch_area_derivative_lower_bound_of_length {I L : ℝ → ℝ} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (hL : ∀ᵐ t : ℝ, a ≤ t → δ ≤ L t)
    (hcs : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv I t) :
    ∀ᵐ t : ℝ, a ≤ t → (δ ^ 2 / (2 * Real.pi)) / t ≤ deriv I t := by
  filter_upwards [hL, hcs] with t htL htcs ht
  have htpos : 0 < t := ha.trans_le ht
  have hs : δ ^ 2 ≤ (L t) ^ 2 := pow_le_pow_left₀ hδ.le (htL ht) 2
  have hb := hs.trans (htcs ht)
  apply (div_le_iff₀ htpos).mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  nlinarith

end MCWDClassification
