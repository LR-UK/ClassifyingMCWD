module
public import MCWDClassification.FiniteCoverageWeightedTrace
public import MCWDClassification.SphericalTraceSetLimits
public import MCWDClassification.AhlforsAffineTraceUnion
public import MCWDClassification.UniformPositiveAffineTestTrace
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Exact finite original-image coverage integrates to the ORIGINAL affine
spherical trace, even when the line lies on a slit. Finite endpoint images
are removed only on the original parameter measure, where their inverse
image is proved null from affine injectivity. -/
theorem affine_finite_coverage_trace_eq_sum
    {β : Type*} (I : Finset β) (V : β → Set ℂ)
    (hV : ∀ b ∈ I,MeasurableSet (V b)) (m : ℂ → ℕ∞)
    (E : Set ℂ) (hE : E.Finite) (w v : ℂ) (hv : v ≠ 0)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (hcount : ∀ s ∈ J,w+s • v ∉ E →
      m (w+s • v) = ((I.filter (fun b => w+s • v ∈ V b)).card : ℕ∞)) :
    (∫⁻ s in J,(m (w+s • v) : ℝ≥0∞)*
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • v : ℂ) : OnePoint ℂ)) s‖ₑ) =
      ∑ b ∈ I,affineSphericalTrace w v J (V b) := by
  let F := fun s : ℝ => w+s • v
  let μ := volume.restrict J
  have hFi : Injective F := by
    intro s t heq
    have hz : (s-t) • v = 0 := by rw [sub_smul,add_left_cancel heq,sub_self]
    rcases smul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · exact False.elim (hv h)
  have hbad : (F ⁻¹' E).Finite := hE.preimage hFi.injOn
  have hAE : ∀ᵐ s ∂μ,m (F s) = ((I.filter (fun b => F s ∈ V b)).card : ℕ∞) := by
    filter_upwards [hbad.countable.ae_notMem μ,ae_restrict_mem hJ] with s hsE hsJ
    exact hcount s hsJ hsE
  have hmeas : Measurable F := by dsimp [F];fun_prop
  have heq := lintegral_ae_finite_coverage_eq_sum μ I (fun b => F ⁻¹' V b)
    (fun b hb => (hV b hb).preimage hmeas) (fun s => m (F s)) hAE _
    (measurable_affine_spherical_speed w v)
  calc
    _ = ∑ b ∈ I,∫⁻ s in F ⁻¹' V b,
        ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • v : ℂ) : OnePoint ℂ)) s‖ₑ ∂μ := heq
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      exact (affineSphericalTrace_eq_parameter_setIntegral w v J (hV b hb)).symm

/-- A genuine nondegenerate ORIGINAL affine parameter interval has
positive finite full spherical trace. Positivity reuses the checked
uniform trace theorem; finiteness follows from the exact sphere speed. -/
theorem affine_full_interval_trace_pos_finite
    (w v : ℂ) (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < affineSphericalTrace w v (Icc (-r) r) univ ∧
      affineSphericalTrace w v (Icc (-r) r) univ ≠ ∞ := by
  obtain ⟨c,hc,hbound⟩ := affine_interior_test_segment_uniform_trace_pos w v 0 hv hr
    (U := univ) (by intros;trivial)
  have hpos : 0 < affineSphericalTrace w v (Icc (-r) r) univ := by
    have h := hbound (r/2) ⟨by linarith,by linarith⟩
    simpa only [smul_zero,add_zero] using (ENNReal.ofReal_pos.mpr hc).trans_le h
  refine ⟨hpos,?_⟩
  have hspeed (s : ℝ) :
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • v : ℂ) : OnePoint ℂ)) s‖ₑ ≤
        ENNReal.ofReal (2*‖v‖) := by
    have hd : HasDerivAt (fun u : ℝ => w+u • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add w
    rw [←ofReal_norm,norm_deriv_stereoEmbed_coe_curve hd.differentiableAt,hd.deriv]
    exact ENNReal.ofReal_le_ofReal (div_le_self (by positivity) (by nlinarith [sq_nonneg ‖w+s • v‖]))
  have hle : affineSphericalTrace w v (Icc (-r) r) univ ≤
      ENNReal.ofReal (2*‖v‖)*volume (Icc (-r) r) := by
    unfold affineSphericalTrace
    simp only [mem_univ,ofPred_true,inter_univ]
    exact (lintegral_mono hspeed).trans_eq (by rw [lintegral_const,Measure.restrict_apply_univ])
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_lt_top.ne) hle

/-- ORIGINAL affine coverage fractions, normalized by the true original
full test trace, give the normalized boundary count and each are at most
one. All denominator positivity/finiteness is derived. -/
theorem affine_finite_coverage_normalized_sum_and_bounds
    {β : Type*} (I : Finset β) (V : β → Set ℂ)
    (hV : ∀ b ∈ I,MeasurableSet (V b)) (m : ℂ → ℕ∞)
    (E : Set ℂ) (hE : E.Finite) (w v : ℂ) (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hcount : ∀ s ∈ Icc (-r) r,w+s • v ∉ E →
      m (w+s • v) = ((I.filter (fun b => w+s • v ∈ V b)).card : ℕ∞)) :
    (∫⁻ s in Icc (-r) r,(m (w+s • v) : ℝ≥0∞)*
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((w+u • v : ℂ) : OnePoint ℂ)) s‖ₑ)/
        affineSphericalTrace w v (Icc (-r) r) univ =
      ∑ b ∈ I,affineSphericalTrace w v (Icc (-r) r) (V b)/
        affineSphericalTrace w v (Icc (-r) r) univ ∧
      ∀ b ∈ I,affineSphericalTrace w v (Icc (-r) r) (V b) ≠ ∞ ∧
        affineSphericalTrace w v (Icc (-r) r) (V b)/
          affineSphericalTrace w v (Icc (-r) r) univ ≤ 1 := by
  rw [affine_finite_coverage_trace_eq_sum I V hV m E hE w v hv _ measurableSet_Icc hcount]
  refine ⟨ENNReal.sum_div _,?_⟩
  intro b _
  obtain ⟨hpos,hfin⟩ := affine_full_interval_trace_pos_finite w v hv hr
  have hle := affineSphericalTrace_mono w v (Icc (-r) r) (subset_univ (V b))
  exact ⟨ne_top_of_le_ne_top hfin hle,(ENNReal.div_le_iff hpos.ne' hfin).mpr (by simpa using hle)⟩
end MCWDClassification
