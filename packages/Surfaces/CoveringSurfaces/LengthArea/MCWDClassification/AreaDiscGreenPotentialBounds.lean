module
public import MCWDClassification.PlanarLogKernelUniformBound
public import FunctionTheory.Conformal.FiniteBlaschke

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The explicit disc Green kernel averaged over a compact omitted set
is integrable even when the evaluation point belongs to that set. The
logarithmic singularity is controlled by the checked planar estimate. -/
theorem integrableOn_compact_disc_green_kernel
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    IntegrableOn (fun w : ℂ => Real.log ‖1-conj w*z‖-Real.log ‖z-w‖) K volume := by
  have hd : ContinuousOn (fun w : ℂ => Real.log ‖1-conj w*z‖) K := by
    apply ((continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.continuousOn).log
    intro w hw
    exact norm_ne_zero_iff.mpr (FunctionTheory.blaschke_denominator_ne_zero
      (mem_ball_zero_iff.mp (hKdisc hw)) hz)
  have hn : IntegrableOn (fun w : ℂ => Real.log ‖z-w‖) K := by
    simpa only [norm_sub_rev] using integrableOn_compact_planar_log_distance hK z
  exact (hd.integrableOn_compact hK).sub hn

/-- The explicit Green kernel is strictly positive at distinct interior
points. This uses the existing exact Blaschke norm identity. -/
theorem disc_green_kernel_pos {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (hzw : z ≠ w) : 0 < Real.log ‖1-conj w*z‖-Real.log ‖z-w‖ := by
  have hnum : ‖z-w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw)
  have hden : ‖1-conj w*z‖ ≠ 0 := norm_ne_zero_iff.mpr
    (FunctionTheory.blaschke_denominator_ne_zero hw hz.le)
  have he : Real.log ‖1-conj w*z‖-Real.log ‖z-w‖ =
      -Real.log ‖FunctionTheory.blaschkeFactor w z‖ := by
    rw [FunctionTheory.blaschkeFactor, norm_div, Real.log_div hnum hden]
    ring
  rw [he]
  apply neg_pos.mpr
  apply Real.log_neg
  · exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hzw)
      (FunctionTheory.blaschke_denominator_ne_zero hw hz.le))
  · exact FunctionTheory.norm_blaschkeFactor_lt_one hw hz

/-- The ACTUAL area-averaged disc Green kernel is nonnegative throughout
the disc. Its single total-log singular value is removed by the atomless
area measure, not by a pointwise nonnegativity assumption. -/
theorem compact_disc_green_potential_nonneg
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ ∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖) := by
  have hne : ∀ᵐ w : ℂ ∂volume, w ≠ z := by simp [ae_iff]
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict hK.measurableSet,
    ae_restrict_of_ae (s := K) hne] with w hw hwz
  exact (disc_green_kernel_pos hz (mem_ball_zero_iff.mp (hKdisc hw)) hwz.symm).le

/-- On the actual unit circle the averaged Green potential is exactly
zero. Continuity at that circle and harmonicity off the omitted compact
set are separate obligations, not inferred from this identity. -/
theorem compact_disc_green_potential_circle_zero
    {K : Set ℂ} (hKdisc : K ⊆ ball 0 1) {z : ℂ} (hz : ‖z‖ = 1) :
    (∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)) = 0 := by
  have hf : ∀ w ∈ K, Real.log ‖1-conj w*z‖-Real.log ‖z-w‖ = 0 := by
    intro w hw
    have hwd : ‖w‖ < 1 := mem_ball_zero_iff.mp (hKdisc hw)
    have hn := FunctionTheory.norm_blaschkeFactor_eq_one hwd hz
    rw [FunctionTheory.blaschkeFactor, norm_div] at hn
    have he := (div_eq_one_iff_eq (norm_ne_zero_iff.mpr
      (FunctionTheory.blaschke_denominator_ne_zero hwd hz.le))).mp hn
    simp only [he, sub_self]
  exact setIntegral_eq_zero_of_forall_eq_zero hf

/-- The explicit area-averaged Green potential is uniformly bounded on
the whole unit disc. The bound is DERIVED from the logarithmic kernel
estimate and finite area of the actual compact carrier. -/
theorem compact_disc_green_potential_uniform_bound
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1,
      0 ≤ (∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)) ∧
      (∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)) ≤ M := by
  obtain ⟨C,hC,hlogbound⟩ := uniform_compact_planar_log_distance_integral_bound
  refine ⟨(∫ _w in K, (2 : ℝ))+C,add_nonneg (integral_nonneg (fun _ => by norm_num)) hC,?_⟩
  intro z hz
  refine ⟨compact_disc_green_potential_nonneg hK hKdisc (mem_ball_zero_iff.mp hz),?_⟩
  have hg := integrableOn_compact_disc_green_kernel hK hKdisc (mem_ball_zero_iff.mp hz).le
  have hc : IntegrableOn (fun _w : ℂ => (2 : ℝ)) K := integrableOn_const hK.measure_lt_top.ne
  have hl := (integrableOn_compact_planar_log_distance hK z).abs
  have hle : (∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)) ≤
      ∫ w in K, ((2 : ℝ)+|Real.log ‖w-z‖|) := by
    apply integral_mono_ae hg (hc.add hl)
    filter_upwards [self_mem_ae_restrict hK.measurableSet] with w hw
    have hw1 := mem_ball_zero_iff.mp (hKdisc hw)
    have hz1 := mem_ball_zero_iff.mp hz
    have hden : ‖1-conj w*z‖ ≤ 2 := by
      calc ‖1-conj w*z‖ ≤ ‖(1 : ℂ)‖+‖conj w*z‖ := norm_sub_le _ _
           _ = 1+‖w‖*‖z‖ := by rw [norm_one,norm_mul,Complex.norm_conj]
           _ ≤ 2 := by nlinarith [norm_nonneg w,norm_nonneg z]
    have hdenlog := (Real.log_le_self (norm_nonneg (1-conj w*z))).trans hden
    have hnum := neg_le_abs (Real.log ‖w-z‖)
    change Real.log ‖1-conj w*z‖-Real.log ‖z-w‖ ≤ 2+|Real.log ‖w-z‖|
    rw [norm_sub_rev z w]
    linarith
  rw [integral_add hc hl] at hle
  exact hle.trans (by linarith [hlogbound K hK hKdisc z hz])

/-- Positive planar area of the omitted compact set makes its ACTUAL
Green potential positive at every interior point outside the carrier.
No nonzero-potential or capacity hypothesis is supplied. -/
theorem compact_disc_green_potential_pos_of_area_pos
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1)
    (harea : volume K ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) (hzK : z ∉ K) :
    0 < ∫ w in K, (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖) := by
  let q : ℂ → ℝ := fun w => Real.log ‖1-conj w*z‖-Real.log ‖z-w‖
  have hp (w : ℂ) (hw : w ∈ K) : 0 < q w :=
    disc_green_kernel_pos hz (mem_ball_zero_iff.mp (hKdisc hw)) (fun he => hzK (he.symm ▸ hw))
  have hn : 0 ≤ᵐ[volume.restrict K] q := by
    filter_upwards [self_mem_ae_restrict hK.measurableSet] with w hw
    exact (hp w hw).le
  apply (integral_pos_iff_support_of_nonneg_ae hn
    (integrableOn_compact_disc_green_kernel hK hKdisc hz.le)).mpr
  have hm : volume K ≤ (volume.restrict K) (Function.support q) := by
    calc volume K = (volume.restrict K) K := by simp [hK.measurableSet]
         _ ≤ (volume.restrict K) (Function.support q) := measure_mono
           (fun w hw => (hp w hw).ne')
  exact (bot_lt_iff_ne_bot.mpr harea).trans_le hm

end MCWDClassification
