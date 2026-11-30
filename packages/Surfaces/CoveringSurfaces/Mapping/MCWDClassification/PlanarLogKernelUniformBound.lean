module
public import MCWDClassification.PlanarLogKernelIntegrability
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function
noncomputable section
namespace MCWDClassification

/-- A fixed finite integral bounds every translated inverse-distance
kernel over every subset of the unit disc. The bound is derived by Haar
translation and inclusion in the fixed closed radius2 disc. -/
theorem uniform_planar_inverse_distance_integral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set ℂ, K ⊆ ball 0 1 → ∀ z ∈ ball (0 : ℂ) 1,
      (∫ w in K, ‖w-z‖⁻¹) ≤ C := by
  let C : ℝ := ∫ v in closedBall (0 : ℂ) 2, ‖v‖⁻¹
  refine ⟨C, integral_nonneg (fun v => inv_nonneg.mpr (norm_nonneg v)), ?_⟩
  intro K hK z hz
  have hsub : (fun w : ℂ => w-z) '' K ⊆ closedBall (0 : ℂ) 2 := by
    rintro v ⟨w,hw,rfl⟩
    apply mem_closedBall_zero_iff.mpr
    exact (norm_sub_le w z).trans ((add_lt_add (mem_ball_zero_iff.mp (hK hw))
      (mem_ball_zero_iff.mp hz)).le.trans (by norm_num))
  rw [←(measurePreserving_sub_right (volume : Measure ℂ) z).setIntegral_image_emb
    (Homeomorph.subRight z).measurableEmbedding (fun v : ℂ => ‖v‖⁻¹) K]
  exact setIntegral_mono_set
    (planar_inverse_norm_locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 2))
    (Eventually.of_forall fun v => inv_nonneg.mpr (norm_nonneg v))
    (Eventually.of_forall fun v hv => hsub hv)

/-- The planar logarithmic singularity on a radius2 disc has an explicit
inverse-distance majorant. The value at its centre is handled separately
using Mathlib's total real logarithm convention. -/
theorem abs_log_norm_le_five_inv_norm {v : ℂ} (hv : ‖v‖ ≤ 2) :
    |Real.log ‖v‖| ≤ 5*‖v‖⁻¹ := by
  by_cases hzero : ‖v‖ = 0
  · simp [hzero]
  have hpos : 0 < ‖v‖ := (norm_nonneg _).lt_of_ne' hzero
  have hlog : |Real.log ‖v‖| ≤ ‖v‖+‖v‖⁻¹ := by
    apply abs_le.mpr
    constructor
    · exact (by linarith [norm_nonneg v] : -(‖v‖+‖v‖⁻¹) ≤ -‖v‖⁻¹) |>.trans
        (Real.neg_inv_le_log (norm_nonneg _))
    · exact (Real.log_le_self (norm_nonneg _)).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _)))
  have hnorm : ‖v‖ ≤ 4*‖v‖⁻¹ := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [mul_left_comm ‖v‖ (4 : ℝ), mul_inv_cancel₀ hzero, mul_one]
    nlinarith [norm_nonneg v]
  exact hlog.trans (by linarith)

/-- The averaged absolute logarithmic kernel has a finite uniform bound
for compact omitted sets inside the unit disc and all target points in
that disc. No bounded-potential hypothesis is supplied. -/
theorem uniform_compact_planar_log_distance_integral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 →
      ∀ z ∈ ball (0 : ℂ) 1, (∫ w in K, |Real.log ‖w-z‖|) ≤ C := by
  obtain ⟨C,hC,hbound⟩ := uniform_planar_inverse_distance_integral_bound
  refine ⟨5*C,by positivity,?_⟩
  intro K hK hKdisc z hz
  have hi : IntegrableOn (fun w : ℂ => 5*‖w-z‖⁻¹) K :=
    (integrableOn_compact_planar_inverse_distance hK z).const_mul 5
  have hlog : IntegrableOn (fun w : ℂ => |Real.log ‖w-z‖|) K :=
    (integrableOn_compact_planar_log_distance hK z).abs
  calc
    (∫ w in K, |Real.log ‖w-z‖|) ≤ ∫ w in K, 5*‖w-z‖⁻¹ := by
      apply integral_mono_ae hlog hi
      filter_upwards [self_mem_ae_restrict hK.measurableSet] with w hw
      apply abs_log_norm_le_five_inv_norm
      exact (norm_sub_le w z).trans ((add_lt_add (mem_ball_zero_iff.mp (hKdisc hw))
        (mem_ball_zero_iff.mp hz)).le.trans (by norm_num))
    _ = 5*(∫ w in K, ‖w-z‖⁻¹) := integral_const_mul _ _
    _ ≤ 5*C := mul_le_mul_of_nonneg_left (hbound K hKdisc z hz) (by norm_num)

end MCWDClassification
