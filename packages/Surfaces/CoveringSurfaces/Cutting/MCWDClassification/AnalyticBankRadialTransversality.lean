module
public import MCWDClassification.AnalyticParallelBankMetricControl
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Squared radial velocity in the ORIGINAL inverse-axis chart. -/
def inverseAxisRadialVelocity (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ) (p z : ℂ) : ℝ :=
  2 * inner ℝ (e.symm z - p) (deriv e.symm z * ((d : ℂ)*Complex.I))

theorem inverse_axis_bank_radial_deriv
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d h t : ℝ} (hd : d ≠ 0) (p : ℂ)
    (ht : inverseAxisOffsetCoord d h t ∈ e.target) :
    HasDerivAt (fun t => ‖inverseAxisBank e d h t-p‖^2)
      (inverseAxisRadialVelocity e d p (inverseAxisOffsetCoord d h t)) t := by
  obtain ⟨ha,heq,_⟩ := inverse_axis_offset_bank_regular e hei hd ht
  have hh := (ha.differentiableAt.hasDerivAt.sub_const p).norm_sq
  simpa only [heq,inverseAxisRadialVelocity,inverseAxisBank] using hh

/-- Positive radial transversality on a compact ORIGINAL edge bracket persists
for every sufficiently small signed bank offset. No trimming conclusion is an input. -/
theorem inverse_axis_banks_uniform_radial_transversality
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (p : ℂ)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hpos : ∀ t ∈ Icc a b,
      0 < deriv (fun u => ‖inverseAxisBank e d 0 u-p‖^2) t) :
    ∃ η : ℝ,0 < η ∧ ∀ h : ℝ,|h| ≤ η →
      (∀ t ∈ Icc a b,inverseAxisOffsetCoord d h t ∈ e.target ∧
        0 < deriv (fun u => ‖inverseAxisBank e d h u-p‖^2) t) ∧
      StrictMonoOn (fun t => ‖inverseAxisBank e d h t-p‖^2) (Icc a b) := by
  let D := inverseAxisRadialVelocity e d p
  have hD : ContinuousOn D e.target :=
    continuousOn_const.mul ((hei.continuousOn.sub continuousOn_const).inner
      (hei.deriv.continuousOn.mul continuousOn_const))
  let O := e.target ∩ D ⁻¹' Ioi 0
  have hO : IsOpen O := hD.isOpen_inter_preimage e.open_target isOpen_Ioi
  let A := inverseAxisOffsetCoord d 0 '' Icc a b
  have hc : Continuous (inverseAxisOffsetCoord d 0) := by
    unfold inverseAxisOffsetCoord
    fun_prop
  have hA : IsCompact A := isCompact_Icc.image hc
  have hAO : A ⊆ O := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨htarget t ht,?_⟩
    change 0 < inverseAxisRadialVelocity e d p (inverseAxisOffsetCoord d 0 t)
    rw [← (inverse_axis_bank_radial_deriv e hei hd p (htarget t ht)).deriv]
    exact hpos t ht
  obtain ⟨η,hη,hηO⟩ := hA.exists_cthickening_subset_open hO hAO
  refine ⟨η,hη,?_⟩
  intro h hh
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : inverseAxisOffsetCoord d h t ∈ O := by
    apply hηO
    apply mem_cthickening_of_dist_le _ (inverseAxisOffsetCoord d 0 t) η A ⟨t,ht,rfl⟩
    simpa only [inverseAxisOffsetCoord_dist_zero] using hh
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      0 < deriv (fun u => ‖inverseAxisBank e d h u-p‖^2) t := by
    rw [(inverse_axis_bank_radial_deriv e hei hd p (hmem t ht).1).deriv]
    exact (hmem t ht).2
  refine ⟨fun t ht => ⟨(hmem t ht).1,hder t ht⟩,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro t ht
    exact (inverse_axis_bank_radial_deriv e hei hd p (hmem t ht).1).continuousAt.continuousWithinAt
  · intro t ht
    exact hder t (interior_subset ht)
end MCWDClassification
