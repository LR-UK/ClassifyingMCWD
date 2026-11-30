module
public import MCWDClassification.Section5InfiniteBlaschkeProducts
public import MCWDClassification.Section5BoundedFatou

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The normalizing phase changes no hyperbolic Green kernel. -/
theorem norm_normalizedBlaschkeFactor_eq {a z : ℂ} :
    ‖normalizedBlaschkeFactor a z‖ = ‖FunctionTheory.blaschkeFactor a z‖ := by
  by_cases ha : a = 0
  · simp [normalizedBlaschkeFactor, FunctionTheory.blaschkeFactor, ha]
  · rw [normalizedBlaschkeFactor, ite_eq_right ha, norm_mul,
      norm_blaschke_normalizing_phase ha, one_mul]

/-- At the origin the norm of the normalized factor is the norm of its zero. -/
theorem norm_normalizedBlaschkeFactor_zero (a : ℂ) :
    ‖normalizedBlaschkeFactor a 0‖ = ‖a‖ := by
  rw [norm_normalizedBlaschkeFactor_eq]
  simp [FunctionTheory.blaschkeFactor]

/-- The logarithm of an infinite Blaschke product is the sum of the logarithms
of its factors, at every point away from the prescribed zeros. -/
theorem log_norm_normalizedBlaschkeProduct {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    {z : ℂ} (hz : ‖z‖ < 1) (hza : ∀ i, z ≠ a i) :
    Real.log ‖normalizedBlaschkeProduct a z‖ =
      ∑' i, Real.log ‖normalizedBlaschkeFactor (a i) z‖ := by
  have hp := ((hasProdLocallyUniformlyOn_normalizedBlaschkeFactor ha hs).hasProd
    (mem_ball_zero_iff.mpr hz)).multipliable
  have hpos : ∀ i, 0 < ‖normalizedBlaschkeFactor (a i) z‖ :=
    fun i => norm_pos_iff.mpr (normalizedBlaschkeFactor_ne_zero (ha i) hz (hza i))
  change Real.log ‖∏' i, normalizedBlaschkeFactor (a i) z‖ = _
  rw [hp.norm_tprod, ← Real.rexp_tsum_eq_tprod hpos
    (summable_log_norm_normalizedBlaschkeFactor ha hs hz), Real.log_exp]

/-- The positive disc Green-kernel series is the negative logarithm of the
norm of the corresponding Blaschke product. This is the analytic adapter for
Myrberg's existing Green-function deck-sum formula. -/
theorem neg_log_norm_normalizedBlaschkeProduct {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    {z : ℂ} (hz : ‖z‖ < 1) (hza : ∀ i, z ≠ a i) :
    -Real.log ‖normalizedBlaschkeProduct a z‖ =
      ∑' i, -Real.log ‖FunctionTheory.blaschkeFactor (a i) z‖ := by
  rw [log_norm_normalizedBlaschkeProduct ha hs hz hza, ← tsum_neg]
  congr 1
  funext i
  rw [norm_normalizedBlaschkeFactor_eq]

/-- The Blaschke condition at the origin gives an absolutely summable
positive Green-kernel series there when the zero set omits the origin. -/
theorem summable_discGreen_at_zero {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖)) :
    Summable (fun i => -Real.log ‖a i‖) := by
  have h := summable_log_norm_normalizedBlaschkeFactor ha hs (z := 0) (by norm_num)
  simpa only [norm_normalizedBlaschkeFactor_zero] using h.neg

/-- Fatou's theorem applies to the constructed product, without any radial-limit
hypothesis on the product or on the Green potential. -/
theorem normalizedBlaschkeProduct_radial_limits_ae {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖)) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ,
      Tendsto (fun r : ℝ => normalizedBlaschkeProduct a (r * circleMap 0 1 θ))
        (𝓝[<] 1) (𝓝 w) := by
  exact bounded_holomorphic_radial_limits_ae _
    (differentiableOn_normalizedBlaschkeProduct ha hs) 1 (by norm_num)
    (fun z hz => norm_normalizedBlaschkeProduct_le_one ha hs (mem_ball_zero_iff.mp hz))

end MCWDClassification
