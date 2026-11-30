module
public import MCWDClassification.TranslationModels
public import RiemannDynamics.Hyperbolic.DiskModel.DiskMetric

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Holomorphy of the existing RiemannDynamics Cayley map on the unit disc. -/
theorem analyticOnNhd_cayleyToHalfPlane :
    AnalyticOnNhd ℂ RiemannDynamics.cayleyToHalfPlane (ball (0 : ℂ) 1) := by
  intro z hz
  unfold RiemannDynamics.cayleyToHalfPlane
  exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) (RiemannDynamics.one_sub_ne_zero_of_mem_ball hz)

/-- Holomorphy of its inverse on the upper half-plane. -/
theorem analyticOnNhd_halfPlaneToCayley :
    AnalyticOnNhd ℂ RiemannDynamics.halfPlaneToCayley translationHalfPlane := by
  intro z hz
  unfold RiemannDynamics.halfPlaneToCayley
  exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
    (RiemannDynamics.add_I_ne_zero_of_im_pos hz)

/-- The analytic inverse-coordinate data for the half-plane model, reusing
RiemannDynamics for both image inclusions and both inverse identities. -/
theorem cayley_halfPlane_conformal_data :
    AnalyticOnNhd ℂ RiemannDynamics.cayleyToHalfPlane (ball (0 : ℂ) 1) ∧
    AnalyticOnNhd ℂ RiemannDynamics.halfPlaneToCayley translationHalfPlane ∧
    MapsTo RiemannDynamics.cayleyToHalfPlane (ball (0 : ℂ) 1) translationHalfPlane ∧
    MapsTo RiemannDynamics.halfPlaneToCayley translationHalfPlane (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1,
      RiemannDynamics.halfPlaneToCayley (RiemannDynamics.cayleyToHalfPlane z) = z) ∧
    (∀ z ∈ translationHalfPlane,
      RiemannDynamics.cayleyToHalfPlane (RiemannDynamics.halfPlaneToCayley z) = z) := by
  refine ⟨analyticOnNhd_cayleyToHalfPlane, analyticOnNhd_halfPlaneToCayley, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => RiemannDynamics.cayleyToHalfPlane_im_pos hz
  · exact fun z hz => RiemannDynamics.halfPlaneToCayley_mem_ball hz
  · exact fun z hz => RiemannDynamics.halfPlaneToCayley_cayleyToHalfPlane hz
  · exact fun z hz => RiemannDynamics.cayleyToHalfPlane_halfPlaneToCayley hz

end MCWDClassification
