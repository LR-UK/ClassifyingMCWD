module
public import MCWDClassification.CayleyTranslationCoordinates

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Cayley coordinate whose boundary pole is the chosen circle point. -/
def boundaryCayley (a : Circle) (z : ℂ) : ℂ :=
  RiemannDynamics.cayleyToHalfPlane ((a : ℂ)⁻¹ * z)

/-- Its inverse is the existing inverse Cayley map followed by a rotation. -/
def boundaryCayleyInv (a : Circle) (w : ℂ) : ℂ :=
  (a : ℂ) * RiemannDynamics.halfPlaneToCayley w

theorem boundaryCayley_denominator_eq_zero_iff (a : Circle) (z : ℂ) :
    1 - (a : ℂ)⁻¹ * z = 0 ↔ z = (a : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := norm_pos_iff.mp (by simp)
  rw [sub_eq_zero]
  constructor
  · intro h
    apply mul_left_cancel₀ (inv_ne_zero ha)
    simpa [ha] using h.symm
  · rintro rfl
    simp [ha]

theorem boundaryCayley_mapsTo (a : Circle) :
    MapsTo (boundaryCayley a) (ball (0 : ℂ) 1) translationHalfPlane := by
  intro z hz
  apply RiemannDynamics.cayleyToHalfPlane_im_pos
  simpa only [mem_ball_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul] using hz

theorem boundaryCayleyInv_mapsTo (a : Circle) :
    MapsTo (boundaryCayleyInv a) translationHalfPlane (ball (0 : ℂ) 1) := by
  intro w hw
  have h := RiemannDynamics.halfPlaneToCayley_mem_ball hw
  simpa only [boundaryCayleyInv, mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul] using h

theorem analyticOnNhd_boundaryCayley (a : Circle) :
    AnalyticOnNhd ℂ (boundaryCayley a) (ball (0 : ℂ) 1) := by
  intro z hz
  have hrot : (a : ℂ)⁻¹ * z ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul] using hz
  unfold boundaryCayley RiemannDynamics.cayleyToHalfPlane
  exact (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (RiemannDynamics.one_sub_ne_zero_of_mem_ball hrot)

theorem analyticOnNhd_boundaryCayleyInv (a : Circle) :
    AnalyticOnNhd ℂ (boundaryCayleyInv a) translationHalfPlane := by
  intro w hw
  exact analyticAt_const.mul (analyticOnNhd_halfPlaneToCayley w hw)

theorem boundaryCayleyInv_boundaryCayley (a : Circle) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : boundaryCayleyInv a (boundaryCayley a z) = z := by
  have ha : (a : ℂ) ≠ 0 := norm_pos_iff.mp (by simp)
  have hrot : (a : ℂ)⁻¹ * z ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul] using hz
  unfold boundaryCayleyInv boundaryCayley
  rw [RiemannDynamics.halfPlaneToCayley_cayleyToHalfPlane hrot]
  simp [ ha]

theorem boundaryCayley_boundaryCayleyInv (a : Circle) {w : ℂ}
    (hw : w ∈ translationHalfPlane) : boundaryCayley a (boundaryCayleyInv a w) = w := by
  have ha : (a : ℂ) ≠ 0 := norm_pos_iff.mp (by simp)
  unfold boundaryCayley boundaryCayleyInv
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  exact RiemannDynamics.cayleyToHalfPlane_halfPlaneToCayley hw

end MCWDClassification
