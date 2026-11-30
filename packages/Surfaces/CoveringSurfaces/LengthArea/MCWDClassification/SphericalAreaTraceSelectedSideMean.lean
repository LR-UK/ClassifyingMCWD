module
public import MCWDClassification.JointSphericalAreaTraceMeans
public import MCWDClassification.BothCellTargetActualMixedSeparator
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal NNReal
namespace MCWDClassification
/-- Convert the proved simultaneous selected-side area/ORIGINAL trace
bounds into the genuine normalized mean discrepancy. All complementary
masses and finiteness are derived from the SAME actual base/parameter set. -/
theorem spherical_area_original_trace_normalized_side_bound
    {U W : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U) (hbU : IsBounded U)
    (hW : MeasurableSet W) (hWU : W ⊆ U)
    {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (x v : ℂ) (hv : v ≠ 0) (J : Set ℝ)
    (htracepos : 0 < (affineSphericalTrace x v J U).toReal)
    (hside :
      ((∫⁻ z in W,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4*(ENNReal.ofReal (a*L)*NNReal.pi) ∧
        affineSphericalTrace x v J W ≤ ENNReal.ofReal (b*L)) ∨
      ((∫⁻ z in U \ W,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4*(ENNReal.ofReal (a*L)*NNReal.pi) ∧
        affineSphericalTrace x v J (U \ W) ≤ ENNReal.ofReal (b*L))) :
    |(∫⁻ z in W,ENNReal.ofReal (4/(1+‖z‖^2)^2)).toReal /
        (∫⁻ z in U,ENNReal.ofReal (4/(1+‖z‖^2)^2)).toReal -
      (affineSphericalTrace x v J W).toReal / (affineSphericalTrace x v J U).toReal| ≤
      ((4*(a*Real.pi))/(∫⁻ z in U,ENNReal.ofReal (4/(1+‖z‖^2)^2)).toReal +
        b/(affineSphericalTrace x v J U).toReal)*L := by
  have hAfin : (∫⁻ z in U,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hbU.measure_lt_top.ne)
      (spherical_chart_area_le_four_volume U)
  have hApos := bounded_open_spherical_area_toReal_pos hU hcU.nonempty hbU.isCompact_closure
  obtain ⟨M,hM,hbound⟩ := hbU.exists_pos_norm_le
  have hUball : U ⊆ closedBall (0 : ℂ) M := by
    intro z hz
    simpa only [mem_closedBall,dist_zero_right] using hbound z hz
  have hTfin : affineSphericalTrace x v J U ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ball_subset_affine_spherical_trace_bound hM.le hUball x v hv J)
  have hareaAdd := weighted_setIntegral_real_partition volume
    (fun z : ℂ => ENNReal.ofReal (4/(1+‖z‖^2)^2)) hW hWU hAfin
  have htraceAdd := affineSphericalTrace_real_partition hU.measurableSet hW hWU x v J hTfin
  have hreal {S : Set ℂ}
      (harea : (∫⁻ z in S,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
        4*(ENNReal.ofReal (a*L)*NNReal.pi))
      (htrace : affineSphericalTrace x v J S ≤ ENNReal.ofReal (b*L)) :
      (∫⁻ z in S,ENNReal.ofReal (4/(1+‖z‖^2)^2)).toReal ≤ (4*(a*Real.pi))*L ∧
        (affineSphericalTrace x v J S).toReal ≤ b*L := by
    have hfin : (4*(ENNReal.ofReal (a*L)*NNReal.pi) : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    have hh := ENNReal.toReal_mono hfin harea
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htrace
    rw [ENNReal.toReal_ofReal (mul_nonneg hb hL)] at ht
    refine ⟨?_,ht⟩
    have heq : (4*(ENNReal.ofReal (a*L)*NNReal.pi) : ℝ≥0∞).toReal = (4*(a*Real.pi))*L := by
      rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg ha hL)]
      have hpi : (NNReal.pi : ℝ≥0∞).toReal = Real.pi := rfl
      rw [hpi]
      norm_num
      ring
    rwa [heq] at hh
  apply normalized_joint_side_fraction_bound hApos htracepos
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hareaAdd htraceAdd
  rcases hside with hs | hs
  · exact Or.inl (hreal hs.1 hs.2)
  · exact Or.inr (hreal hs.1 hs.2)
end MCWDClassification
