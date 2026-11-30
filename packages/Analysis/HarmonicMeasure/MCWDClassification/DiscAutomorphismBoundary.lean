module
public import MCWDClassification.DiscAutomorphismUniform

@[expose] public section
open Set Metric
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The existing rational extension of a disc automorphism maps the closed
disc into itself. The norm estimate reuses TauCeti's Poincare defect identity. -/
theorem discAutClosedMap_norm_le_one (e : DiscAut) (z : ClosedDisc) :
    ‖discAutClosedMap e z‖ ≤ 1 := by
  let a : ℂ := e.val.symm discZero
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (e.val.symm discZero).property
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  have hd : 0 < ‖1 - conj a * (z : ℂ)‖ :=
    norm_pos_iff.mpr (discAutClosed_denominator_ne e z)
  have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z : ℂ) a
  have hp : 0 ≤ (1 - ‖(z : ℂ)‖ ^ 2) * (1 - ‖a‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg (z : ℂ)]) (by nlinarith [norm_nonneg a])
  change ‖discAutClosedFormula e z‖ ≤ 1
  rw [discAutClosedFormula, norm_mul, Circle.norm_coe, one_mul, norm_div]
  apply (div_le_one hd).mpr
  change ‖(z : ℂ) - a‖ ≤ ‖1 - conj a * (z : ℂ)‖
  nlinarith [norm_nonneg ((z : ℂ) - a)]

/-- Boundary points stay on the boundary under the rational extension. -/
theorem discAutClosedMap_norm_eq_one (e : DiscAut) (z : ClosedDisc)
    (hz : ‖(z : ℂ)‖ = 1) : ‖discAutClosedMap e z‖ = 1 := by
  let a : ℂ := e.val.symm discZero
  have hd : 0 < ‖1 - conj a * (z : ℂ)‖ :=
    norm_pos_iff.mpr (discAutClosed_denominator_ne e z)
  have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z : ℂ) a
  rw [hz] at h
  have he : ‖(z : ℂ) - a‖ = ‖1 - conj a * (z : ℂ)‖ := by
    nlinarith [norm_nonneg ((z : ℂ) - a)]
  change ‖discAutClosedFormula e z‖ = 1
  rw [discAutClosedFormula, norm_mul, Circle.norm_coe, one_mul, norm_div]
  change ‖(z : ℂ) - a‖ / ‖1 - conj a * (z : ℂ)‖ = 1
  rw [he, div_self (ne_of_gt hd)]

end MCWDClassification
