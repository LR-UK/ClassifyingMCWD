module
public import MCWDClassification.Section5BlaschkeTails
public import MCWDClassification.Section5BoundaryMeanRigidity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- A finite Blaschke factor has its usual boundary value along every radius. -/
theorem normalizedBlaschkeFactor_radial_limit {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    Tendsto (fun r : ℝ => normalizedBlaschkeFactor a (r * circleMap 0 1 θ))
      (𝓝[<] 1) (𝓝 (normalizedBlaschkeFactor a (circleMap 0 1 θ))) := by
  have hz : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hr : Tendsto (fun r : ℝ => (r : ℂ) * circleMap 0 1 θ)
      (𝓝[<] 1) (𝓝 (circleMap 0 1 θ)) := by
    simpa only [Complex.ofReal_one, one_mul] using
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const
        (circleMap 0 1 θ)
  exact (continuousAt_normalizedBlaschkeFactor ha hz.le).tendsto.comp hr

/-- Every convergent normalized Blaschke product whose zero set omits the
origin is an inner function. The proof uses finite heads and bounded harmonic
Poisson means of tails, with the tail value at zero tending to one. -/
theorem normalizedBlaschkeProduct_unimodular_radial_limits_ae {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    (ha0 : ∀ i, a i ≠ 0) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      Tendsto (fun r : ℝ => normalizedBlaschkeProduct a (r * circleMap 0 1 θ))
        (𝓝[<] 1) (𝓝 w) := by
  classical
  obtain ⟨ψ, hψ, hψnorm, hlim, _⟩ := bounded_holomorphic_radial_boundary_and_mean
    (normalizedBlaschkeProduct a) (differentiableOn_normalizedBlaschkeProduct ha hs)
    1 (by norm_num)
    (fun z hz => norm_normalizedBlaschkeProduct_le_one ha hs (mem_ball_zero_iff.mp hz))
  have hle : ∀ᵐ θ : ℝ, ‖ψ (circleMap 0 1 θ)‖ ≤ 1 := by
    filter_upwards [hlim] with θ hθ
    exact norm_radial_limit_le
      (fun z hz => norm_normalizedBlaschkeProduct_le_one ha hs (mem_ball_zero_iff.mp hz)) hθ
  let A := Real.circleAverage (fun ζ => ‖ψ ζ‖) 0 1
  have hA : A ≤ 1 := by
    have h := circleAverage_mono_ae_angle hψnorm (circleIntegrable_const 1 0 1) hle
    simpa only [Real.circleAverage_const] using h
  have hLower (s : Finset ι) :
      (normalizedBlaschkeProduct (fun i : {i // i ∉ s} => a i) 0).re ≤ A := by
    let b : {i // i ∉ s} → ℂ := fun i => a i
    have hb : ∀ i, ‖b i‖ < 1 := fun i => ha i
    have hsb : Summable (fun i => 1 - ‖b i‖) := summable_blaschke_complement hs s
    obtain ⟨φ, hφ, _, hφlim, hφmean⟩ := bounded_holomorphic_radial_boundary_and_mean
      (normalizedBlaschkeProduct b) (differentiableOn_normalizedBlaschkeProduct hb hsb)
      1 (by norm_num)
      (fun z hz => norm_normalizedBlaschkeProduct_le_one hb hsb (mem_ball_zero_iff.mp hz))
    have hφre : CircleIntegrable (fun ζ => (φ ζ).re) 0 1 :=
      ⟨Complex.reCLM.integrable_comp hφ.1, Complex.reCLM.integrable_comp hφ.2⟩
    rw [← hφmean]
    apply circleAverage_mono_ae_angle hφre hψnorm
    filter_upwards [hlim, hφlim] with θ hθ hφθ
    have hp := tendsto_finsetProd s (fun i hi => normalizedBlaschkeFactor_radial_limit (ha i) θ)
    have hprod := hp.mul hφθ
    have hB : Tendsto (fun r : ℝ => normalizedBlaschkeProduct a (r * circleMap 0 1 θ))
        (𝓝[<] 1)
        (𝓝 ((∏ i ∈ s, normalizedBlaschkeFactor (a i) (circleMap 0 1 θ)) *
          φ (circleMap 0 1 θ))) := by
      apply hprod.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
      apply normalizedBlaschkeProduct_head_mul_tail ha hs s
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
        norm_circleMap_zero, abs_one, mul_one]
      exact hr.2
    have heq := tendsto_nhds_unique hθ hB
    have hhead : ‖∏ i ∈ s, normalizedBlaschkeFactor (a i) (circleMap 0 1 θ)‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one (fun i hi => norm_normalizedBlaschkeFactor_boundary (ha i) (by simp))
    have hnorm : ‖φ (circleMap 0 1 θ)‖ = ‖ψ (circleMap 0 1 θ)‖ := by
      rw [heq, norm_mul, hhead, one_mul]
    exact (Complex.re_le_norm _).trans_eq hnorm
  have hTail := (Complex.continuous_re.tendsto 1).comp
    (tendsto_normalizedBlaschkeProduct_tail_zero ha hs ha0)
  have hOne : 1 ≤ A := by
    simpa only [Complex.one_re] using le_of_tendsto hTail (Filter.Eventually.of_forall hLower)
  have hnorm := ae_angle_norm_eq_one_of_mean hψnorm hle (le_antisymm hA hOne)
  filter_upwards [hlim, hnorm] with θ hθ hnormθ
  exact ⟨ψ (circleMap 0 1 θ), hnormθ, hθ⟩

/-- The logarithmic Green-series potential of the constructed product vanishes
along almost every radius. This is proved from unimodular boundary values. -/
theorem normalizedBlaschkeProduct_negLog_radial_zero_ae {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    (ha0 : ∀ i, a i ≠ 0) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r : ℝ => -Real.log ‖normalizedBlaschkeProduct a (r * circleMap 0 1 θ)‖)
      (𝓝[<] 1) (𝓝 0) := by
  filter_upwards [normalizedBlaschkeProduct_unimodular_radial_limits_ae ha hs ha0]
    with θ hθ
  obtain ⟨w, hn, hw⟩ := hθ
  have hne : ‖w‖ ≠ 0 := by rw [hn]; norm_num
  have hlog := (Real.continuousAt_log hne).tendsto.comp hw.norm
  simpa only [hn, Real.log_one, neg_zero, Function.comp_def] using hlog.neg

end MCWDClassification
