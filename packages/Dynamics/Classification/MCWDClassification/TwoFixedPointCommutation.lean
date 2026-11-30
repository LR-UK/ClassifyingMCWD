module
public import MCWDClassification.DiscCayleyAffine

@[expose] public section
open Set Metric
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The affine Cayley formula also holds on the closed disc away from its pole. -/
theorem discAut_fix_one_cayley_closed_affine (e : DiscAut)
    (hfix : discAutClosedMap e ⟨1, by simp⟩ = 1) :
    ∃ A B : ℂ, ∀ z : ClosedDisc, (z : ℂ) ≠ 1 →
      RiemannDynamics.cayleyToHalfPlane (discAutClosedMap e z) =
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
  intro z hz
  change RiemannDynamics.cayleyToHalfPlane (discAutClosedFormula e z) = _
  unfold discAutClosedFormula
  apply cayley_fixed_one_affine_identity u c (conj c) (z : ℂ) hf
  · exact discAutClosed_denominator_ne e z
  · exact sub_ne_zero.mpr (Ne.symm hz)
  · exact hd

/-- Two disc automorphisms fixing 1 and a second common closed-disc point
commute. The finite Cayley image of that point is the common affine centre. -/
theorem discAut_commute_of_fix_one_and_point (e f : DiscAut)
    (he1 : discAutClosedMap e ⟨1, by simp⟩ = 1)
    (hf1 : discAutClosedMap f ⟨1, by simp⟩ = 1)
    (q : ClosedDisc) (hq : (q : ℂ) ≠ 1)
    (heq : discAutClosedMap e q = (q : ℂ))
    (hfq : discAutClosedMap f q = (q : ℂ)) : Commute e f := by
  obtain ⟨A, B, hE⟩ := discAut_fix_one_cayley_closed_affine e he1
  obtain ⟨C, D, hF⟩ := discAut_fix_one_cayley_closed_affine f hf1
  have hEq := hE q hq
  have hFq := hF q hq
  rw [heq] at hEq
  rw [hfq] at hFq
  have hne (z : unitDisc) : (z : ℂ) ≠ 1 :=
    Ne.symm (sub_ne_zero.mp (RiemannDynamics.one_sub_ne_zero_of_mem_ball z.property))
  have he (z : unitDisc) : RiemannDynamics.cayleyToHalfPlane (e.val z : ℂ) =
      A * RiemannDynamics.cayleyToHalfPlane (z : ℂ) + B := by
    simpa only [discIntoClosedDisc, discAutClosedMap_agrees] using hE (discIntoClosedDisc z) (hne z)
  have hf (z : unitDisc) : RiemannDynamics.cayleyToHalfPlane (f.val z : ℂ) =
      C * RiemannDynamics.cayleyToHalfPlane (z : ℂ) + D := by
    simpa only [discIntoClosedDisc, discAutClosedMap_agrees] using hF (discIntoClosedDisc z) (hne z)
  change e * f = f * e
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  change (e.val (f.val z) : ℂ) = (f.val (e.val z) : ℂ)
  have h : RiemannDynamics.cayleyToHalfPlane (e.val (f.val z) : ℂ) =
      RiemannDynamics.cayleyToHalfPlane (f.val (e.val z) : ℂ) := by
    rw [he, hf, hf, he]
    linear_combination (C - 1) * hEq + (1 - A) * hFq
  have hi := congrArg RiemannDynamics.halfPlaneToCayley h
  simpa only [RiemannDynamics.halfPlaneToCayley_cayleyToHalfPlane
    (e.val (f.val z)).property, RiemannDynamics.halfPlaneToCayley_cayleyToHalfPlane
    (f.val (e.val z)).property] using hi

end MCWDClassification

