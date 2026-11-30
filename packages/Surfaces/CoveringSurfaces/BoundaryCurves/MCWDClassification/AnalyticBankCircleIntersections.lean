module
public import MCWDClassification.AnalyticBankRadialTransversality
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- The original inverse-axis banks depend continuously on their signed
coordinate offset at each retained axis point. -/
theorem inverse_axis_bank_offset_continuousAt
    (e : OpenPartialHomeomorph ℂ ℂ) (d t : ℝ)
    (ht : inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ContinuousAt (fun h => inverseAxisBank e d h t) 0 := by
  have hc : Continuous (fun h : ℝ => inverseAxisOffsetCoord d h t) := by
    unfold inverseAxisOffsetCoord
    fun_prop
  exact (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)).comp (f := fun h => inverseAxisOffsetCoord d h t) hc.continuousAt

/-- A transverse ORIGINAL bracket determines a unique intersection of EVERY
sufficiently small signed bank with the SAME physical vertex circle. -/
theorem inverse_axis_banks_unique_circle_intersections
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b ρ : ℝ} (hd : d ≠ 0) (hab : a < b) (hρ : 0 < ρ) (p : ℂ)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hpos : ∀ t ∈ Icc a b,
      0 < deriv (fun u => ‖inverseAxisBank e d 0 u-p‖^2) t)
    (ha : ‖inverseAxisBank e d 0 a-p‖ < ρ)
    (hb : ρ < ‖inverseAxisBank e d 0 b-p‖) :
    ∃ η : ℝ,0 < η ∧ ∀ h : ℝ,|h| ≤ η →
      (∀ t ∈ Icc a b,inverseAxisOffsetCoord d h t ∈ e.target) ∧
      StrictMonoOn (fun t => ‖inverseAxisBank e d h t-p‖^2) (Icc a b) ∧
      ∃! t : ℝ,t ∈ Ioo a b ∧ inverseAxisBank e d h t ∈ sphere p ρ := by
  obtain ⟨η₀,hη₀,hm⟩ := inverse_axis_banks_uniform_radial_transversality e hei hd p htarget hpos
  have hca : ContinuousAt (fun h => ‖inverseAxisBank e d h a-p‖) 0 := ((inverse_axis_bank_offset_continuousAt e d a
    (htarget a (left_mem_Icc.mpr hab.le))).sub continuousAt_const).norm
  have hcb : ContinuousAt (fun h => ‖inverseAxisBank e d h b-p‖) 0 := ((inverse_axis_bank_offset_continuousAt e d b
    (htarget b (right_mem_Icc.mpr hab.le))).sub continuousAt_const).norm
  have hev : ∀ᶠ h : ℝ in 𝓝 0,
      ‖inverseAxisBank e d h a-p‖ < ρ ∧ ρ < ‖inverseAxisBank e d h b-p‖ :=
    (hca.eventually_lt continuousAt_const ha).and (continuousAt_const.eventually_lt hcb hb)
  obtain ⟨δ,hδ,hδv⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min η₀ (δ/2),lt_min hη₀ (half_pos hδ),?_⟩
  intro h hh
  have hh₀ := hh.trans (min_le_left η₀ (δ/2))
  have hsmall : h ∈ ball (0 : ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (hh.trans (min_le_right η₀ (δ/2))).trans_lt (half_lt_self hδ)
  obtain ⟨hla,hlb⟩ := hδv hsmall
  obtain ⟨hder,hmono⟩ := hm h hh₀
  have hcont : ContinuousOn (fun t => ‖inverseAxisBank e d h t-p‖^2) (Icc a b) := by
    intro t ht
    exact (inverse_axis_bank_radial_deriv e hei hd p (hder t ht).1).continuousAt.continuousWithinAt
  have hla2 : ‖inverseAxisBank e d h a-p‖^2 < ρ^2 := by
    nlinarith [norm_nonneg (inverseAxisBank e d h a-p)]
  have hlb2 : ρ^2 < ‖inverseAxisBank e d h b-p‖^2 := by
    nlinarith [norm_nonneg (inverseAxisBank e d h b-p)]
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc hab.le hcont ⟨hla2.le,hlb2.le⟩
  have hti : t ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne ht.1 (fun hh => by subst t; linarith)
    · exact lt_of_le_of_ne ht.2 (fun hh => by subst t; linarith)
  have hts : inverseAxisBank e d h t ∈ sphere p ρ := by
    rw [mem_sphere,dist_eq_norm]
    nlinarith [norm_nonneg (inverseAxisBank e d h t-p)]
  refine ⟨fun t ht => (hder t ht).1,hmono,t,⟨hti,hts⟩,?_⟩
  rintro u ⟨hu,hus⟩
  apply hmono.injOn (Ioo_subset_Icc_self hu) ht
  rw [mem_sphere,dist_eq_norm] at hus
  simpa only [hus] using heq.symm
end MCWDClassification
