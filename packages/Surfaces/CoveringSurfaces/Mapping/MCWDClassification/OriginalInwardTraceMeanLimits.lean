module
public import MCWDClassification.BoundedMultiplicityExactTraceLimit
public import MCWDClassification.AffineFiniteCoverageTrace
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Continuity of the ORIGINAL full affine test trace under actual ambient
parallel shifts, derived from factor2 speed and dominated convergence.
The baseline full trace is positive and finite before taking toReal. -/
theorem original_full_affine_test_trace_shift_tendsto
    (ζ d ν : ℂ) (hd : d ≠ 0) {r : ℝ} (hr : 0 < r)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun j => affineSphericalTrace (ζ+t j • ν) d (Icc (-r) r) univ) atTop
      (𝓝 (affineSphericalTrace ζ d (Icc (-r) r) univ)) ∧
    Tendsto (fun j => (affineSphericalTrace (ζ+t j • ν) d (Icc (-r) r) univ).toReal) atTop
      (𝓝 (affineSphericalTrace ζ d (Icc (-r) r) univ).toReal) := by
  let μ := volume.restrict (Icc (-r) r)
  let σ := fun j s => ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed
    ((ζ+t j • ν+u • d : ℂ) : OnePoint ℂ)) s‖ₑ
  let σ₀ := fun s => ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ
  have hμ : μ univ ≠ ∞ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top.ne
  have hformula (w : ℂ) (s : ℝ) :
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • d : ℂ) : OnePoint ℂ)) s‖ₑ =
        ENNReal.ofReal (2*‖d‖/(1+‖w+s • d‖^2)) := by
    have hh : HasDerivAt (fun u : ℝ => w+u • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add w
    rw [←ofReal_norm,norm_deriv_stereoEmbed_coe_curve hh.differentiableAt,hh.deriv]
  have hσmeas (j : ℕ) : Measurable (σ j) := measurable_affine_spherical_speed (ζ+t j • ν) d
  have hσbound (j : ℕ) (s : ℝ) : σ j s ≤ ENNReal.ofReal (2*‖d‖) := by
    dsimp only [σ]
    rw [hformula]
    exact ENNReal.ofReal_le_ofReal (div_le_self (by positivity) (by nlinarith [sq_nonneg ‖ζ+t j • ν+s • d‖]))
  have hσlim : ∀ᵐ s ∂μ,Tendsto (fun j => σ j s) atTop (𝓝 (σ₀ s)) := by
    apply ae_of_all
    intro s
    have hc : Continuous (fun u : ℝ => ENNReal.ofReal (2*‖d‖/(1+‖ζ+u • ν+s • d‖^2))) := by
      apply ENNReal.continuous_ofReal.comp
      exact continuous_const.div (by fun_prop) (fun _ => by positivity)
    simpa only [σ,σ₀,hformula,zero_smul,add_zero,Function.comp_def] using (hc.tendsto 0).comp ht
  have hh := bounded_multiplicity_trace_tendsto_of_eventual_eq μ hμ (fun _ _ => 1) σ (fun _ => 1) σ₀
    (fun _ => measurable_const) hσmeas 1 (by intros;norm_num) (ENNReal.ofReal (2*‖d‖)) ENNReal.ofReal_ne_top hσbound
    (ae_of_all μ (fun _ => Eventually.of_forall (fun _ => rfl))) hσlim
  simp only [one_mul] at hh
  have hlim : Tendsto (fun j => affineSphericalTrace (ζ+t j • ν) d (Icc (-r) r) univ) atTop
      (𝓝 (affineSphericalTrace ζ d (Icc (-r) r) univ)) := by
    simpa only [affineSphericalTrace,mem_univ,ofPred_true,inter_univ,μ,σ,σ₀] using hh
  exact ⟨hlim,(ENNReal.tendsto_toReal (affine_full_interval_trace_pos_finite ζ d hd hr).2).comp hlim⟩

/-- Pass a derived family of area/ORIGINAL-trace mean bounds to the true
boundary test limit. This is elementary limit algebra; no positivity or
side convention is silently substituted for the actual denominator. -/
theorem original_boundary_mean_bound_of_inward_limits
    {M Λ A b ℓ L : ℝ} (hL : L ≠ 0) (s τ : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 Λ)) (hτ : Tendsto τ atTop (𝓝 L))
    (hbound : ∀ j,|M-s j| ≤ (A+b/τ j)*ℓ) :
    |M-Λ| ≤ (A+b/L)*ℓ := by
  have hleft : Tendsto (fun j => |M-s j|) atTop (𝓝 |M-Λ|) :=
    (tendsto_const_nhds.sub hs).abs
  have hright : Tendsto (fun j => (A+b/τ j)*ℓ) atTop (𝓝 ((A+b/L)*ℓ)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div hτ hL)).mul_const ℓ
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hbound)
end MCWDClassification
