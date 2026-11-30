module
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Complex
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function
noncomputable section
namespace MCWDClassification

/-- The planar inverse-distance majorant is locally integrable, including
its centre. This reuses Mathlib's finite-dimensional power estimate in real
dimension2, with exponent1 strictly below2. -/
theorem planar_inverse_norm_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
  apply locallyIntegrable_of_norm_le_rpow (μ := (volume : Measure ℂ))
    (C := 1) (α := 1) (by norm_num [Complex.finrank_real_complex])
    (by norm_num [Complex.finrank_real_complex])
  · exact Eventually.of_forall (fun z => by simp [Real.rpow_neg_one])
  · exact measurable_norm.inv.aestronglyMeasurable

/-- The actual planar logarithmic kernel is locally integrable at its
singularity: its absolute value is dominated by norm plus inverse norm. -/
theorem planar_log_norm_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) volume := by
  have hh := continuous_norm.locallyIntegrable.add planar_inverse_norm_locallyIntegrable
  apply hh.mono (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
  refine Eventually.of_forall (fun z => ?_)
  change |Real.log ‖z‖| ≤ |‖z‖+‖z‖⁻¹|
  rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))]
  apply abs_le.mpr
  constructor
  · exact (by linarith [norm_nonneg z] : -(‖z‖+‖z‖⁻¹) ≤ -‖z‖⁻¹) |>.trans
      (Real.neg_inv_le_log (norm_nonneg _))
  · exact (Real.log_le_self (norm_nonneg _)).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _)))

/-- Integrability of the actual translated logarithmic kernel over any
compact planar carrier, with no avoidance of its centre assumed. -/
theorem integrableOn_compact_planar_log_distance
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    IntegrableOn (fun w : ℂ => Real.log ‖w-z‖) K volume := by
  have htrans : IsCompact ((fun w : ℂ => w-z) '' K) := hK.image (continuous_id.sub continuous_const)
  have hi := planar_log_norm_locallyIntegrable.integrableOn_isCompact htrans
  exact (measurePreserving_sub_right (volume : Measure ℂ) z).integrableOn_image
    (Homeomorph.subRight z).measurableEmbedding |>.mp hi

/-- The corresponding translated inverse-distance majorant is integrable
on every compact planar carrier, again including its singular point. -/
theorem integrableOn_compact_planar_inverse_distance
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    IntegrableOn (fun w : ℂ => ‖w-z‖⁻¹) K volume := by
  have htrans : IsCompact ((fun w : ℂ => w-z) '' K) := hK.image (continuous_id.sub continuous_const)
  have hi := planar_inverse_norm_locallyIntegrable.integrableOn_isCompact htrans
  exact (measurePreserving_sub_right (volume : Measure ℂ) z).integrableOn_image
    (Homeomorph.subRight z).measurableEmbedding |>.mp hi

end MCWDClassification
