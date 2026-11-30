module
public import MCWDClassification.CayleyAffineFormula

@[expose] public section
open Set Metric
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Fixing the boundary point 1 makes the Cayley-conjugated automorphism affine. -/
theorem discAut_fix_one_cayley_affine (e : DiscAut)
    (hfix : discAutClosedMap e ⟨1, by simp⟩ = 1) :
    ∃ A B : ℂ, ∀ z : unitDisc,
      RiemannDynamics.cayleyToHalfPlane (e.val z : ℂ) =
        A * RiemannDynamics.cayleyToHalfPlane (z : ℂ) + B := by
  let u : ℂ := discAutCircle e
  let c : ℂ := e.val.symm discZero
  have hc : ‖c‖ < 1 := mem_ball_zero_iff.mp (e.val.symm discZero).property
  have hu : ‖u‖ = 1 := Circle.norm_coe _
  have hs1 : 1 - conj c ≠ 0 := by
    simpa [c] using discAutClosed_denominator_ne e ⟨1, by simp⟩
  have hf : u * (1 - c) = 1 - conj c := by
    change u * ((1 - c) / (1 - conj c * 1)) = 1 at hfix
    simp only [mul_one, ← mul_div_assoc] at hfix
    exact (div_eq_iff hs1).mp hfix |>.trans (one_mul _)
  have hd : 1 + u * c ≠ 0 := by
    intro hz
    have he : conj c = -u := by linear_combination hf + hz
    have he' := congrArg norm he
    simp only [norm_neg, hu] at he'
    have hcn : ‖conj c‖ = ‖c‖ := by simp
    rw [hcn] at he'
    linarith
  refine ⟨(1 - u * c + u - conj c) / (2 * (1 + u * c)),
    Complex.I * (1 - u * c - u + conj c) / (2 * (1 + u * c)), ?_⟩
  intro z
  rw [discAutCircle_spec e z]
  apply cayley_fixed_one_affine_identity u c (conj c) (z : ℂ) hf
  · exact discAutClosed_denominator_ne e (discIntoClosedDisc z)
  · exact RiemannDynamics.one_sub_ne_zero_of_mem_ball z.property
  · exact hd

/-- The affine coefficients obtained from a disc automorphism fixing 1 are
real, with positive slope; half-plane surjectivity follows from the inverse
disc automorphism and the existing inverse Cayley coordinate. -/
theorem discAut_fix_one_cayley_real_affine (e : DiscAut)
    (hfix : discAutClosedMap e ⟨1, by simp⟩ = 1) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z : unitDisc,
      RiemannDynamics.cayleyToHalfPlane (e.val z : ℂ) =
        (a : ℂ) * RiemannDynamics.cayleyToHalfPlane (z : ℂ) + (b : ℂ) := by
  obtain ⟨A, B, he⟩ := discAut_fix_one_cayley_affine e hfix
  have hm : MapsTo (fun w => A * w + B) translationHalfPlane translationHalfPlane := by
    intro w hw
    let z : unitDisc := ⟨RiemannDynamics.halfPlaneToCayley w,
      RiemannDynamics.halfPlaneToCayley_mem_ball hw⟩
    have hz : RiemannDynamics.cayleyToHalfPlane (z : ℂ) = w :=
      RiemannDynamics.cayleyToHalfPlane_halfPlaneToCayley hw
    change A * w + B ∈ translationHalfPlane
    rw [← hz, ← he z]
    exact RiemannDynamics.cayleyToHalfPlane_im_pos (e.val z).property
  have hs : SurjOn (fun w => A * w + B) translationHalfPlane translationHalfPlane := by
    intro w hw
    let v : unitDisc := ⟨RiemannDynamics.halfPlaneToCayley w,
      RiemannDynamics.halfPlaneToCayley_mem_ball hw⟩
    let z : unitDisc := e.val.symm v
    refine ⟨RiemannDynamics.cayleyToHalfPlane (z : ℂ),
      RiemannDynamics.cayleyToHalfPlane_im_pos z.property, ?_⟩
    change A * RiemannDynamics.cayleyToHalfPlane (z : ℂ) + B = w
    rw [← he z]
    have hz : e.val z = v := e.val.apply_symm_apply v
    rw [hz]
    exact RiemannDynamics.cayleyToHalfPlane_halfPlaneToCayley hw
  obtain ⟨a, b, ha, hA, hB⟩ := affine_halfPlane_coefficients A B hm hs
  refine ⟨a, b, ha, ?_⟩
  intro z
  simpa [hA, hB] using he z
end MCWDClassification


