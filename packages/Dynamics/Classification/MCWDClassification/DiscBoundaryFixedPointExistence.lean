module
public import MCWDClassification.DiscFixedPointRoots

@[expose] public section
open Set Function Metric
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A disc automorphism without interior fixed points has a boundary fixed
point. The root equation has leading and constant coefficients of equal norm. -/
theorem exists_discBoundaryFixedPoint_of_no_interior_fixed_point (e : DiscAut)
    (hf : ∀ z : unitDisc, e.val z ≠ z) : (discBoundaryFixedPoints e).Nonempty := by
  let a : ℂ := e.val.symm discZero
  have ha : a ≠ 0 := by
    intro h
    apply hf discZero
    apply Subtype.ext
    rw [discAutCircle_spec]
    change (discAutCircle e : ℂ) * ((0 - a) / (1 - conj a * 0)) = 0
    simp [h]
  have hA : conj a ≠ 0 := by
    intro h
    exact ha (by simpa using congrArg conj h)
  have hC : ‖-(discAutCircle e : ℂ) * a‖ = ‖conj a‖ := by
    simp []
  obtain ⟨x, hx, hroot⟩ := complex_quadratic_root_norm_le_one
    (conj a) ((discAutCircle e : ℂ) - 1) (-(discAutCircle e : ℂ) * a) hA hC
  let z : ClosedDisc := ⟨x, mem_closedBall_zero_iff.mpr hx⟩
  have hfix : discAutClosedSelfMap e z = z := by
    apply (discAutClosed_fixed_iff_equation e z).mpr
    simpa only [discAutFixedEquation, z, a, sub_eq_add_neg, neg_mul] using hroot
  have hnot : ¬ ‖x‖ < 1 := by
    intro hlt
    let w : unitDisc := ⟨x, by
      simpa only [unitDisc, TopologicalSpace.Opens.mem_mk, mem_ball_zero_iff] using hlt⟩
    have hw : discAutClosedSelfMap e (discIntoClosedDisc w) = discIntoClosedDisc w := hfix
    rw [discAutClosedSelfMap_agrees] at hw
    apply hf w
    apply Subtype.ext
    exact congrArg (fun v : ClosedDisc => (v : ℂ)) hw
  exact ⟨z, le_antisymm hx (le_of_not_gt hnot), hfix⟩

end MCWDClassification
