module
public import MCWDClassification.DiscBoundaryFixedPoints

@[expose] public section
open Set Function
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Clearing the nonzero denominator in the standard Mobius formula. -/
def discAutFixedEquation (e : DiscAut) (z : ℂ) : ℂ :=
  conj (e.val.symm discZero : ℂ) * z ^ 2 + ((discAutCircle e : ℂ) - 1) * z -
    (discAutCircle e : ℂ) * (e.val.symm discZero : ℂ)

theorem discAutClosed_fixed_iff_equation (e : DiscAut) (z : ClosedDisc) :
    discAutClosedSelfMap e z = z ↔ discAutFixedEquation e (z : ℂ) = 0 := by
  rw [Subtype.ext_iff]
  change (discAutCircle e : ℂ) *
    (((z : ℂ) - (e.val.symm discZero : ℂ)) /
      (1 - conj (e.val.symm discZero : ℂ) * (z : ℂ))) = (z : ℂ) ↔ _
  rw [← mul_div_assoc, div_eq_iff (discAutClosed_denominator_ne e z)]
  unfold discAutFixedEquation
  constructor <;> intro h <;> linear_combination h

/-- A scalar quadratic with three distinct roots has zero coefficients. -/
theorem quadratic_coefficients_zero_of_three_roots (A B C x y z : ℂ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A * x ^ 2 + B * x + C = 0)
    (hy : A * y ^ 2 + B * y + C = 0)
    (hz : A * z ^ 2 + B * z + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hxy' : A * (x + y) + B = 0 := by
    have h : (x - y) * (A * (x + y) + B) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)
  have hxz' : A * (x + z) + B = 0 := by
    have h : (x - z) * (A * (x + z) + B) = 0 := by linear_combination hx - hz
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxz)
  have hA : A = 0 := by
    have h : A * (y - z) = 0 := by linear_combination hxy' - hxz'
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hyz)
  have hB : B = 0 := by simpa [hA] using hxy'
  have hC : C = 0 := by simpa [hA, hB] using hx
  exact ⟨hA, hB, hC⟩

/-- A disc automorphism fixing three distinct closed-disc points is the identity. -/
theorem discAut_eq_one_of_three_closed_fixed_points (e : DiscAut) (x y z : ClosedDisc)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : discAutClosedSelfMap e x = x) (hy : discAutClosedSelfMap e y = y)
    (hz : discAutClosedSelfMap e z = z) : e = 1 := by
  have hx' := (discAutClosed_fixed_iff_equation e x).mp hx
  have hy' := (discAutClosed_fixed_iff_equation e y).mp hy
  have hz' := (discAutClosed_fixed_iff_equation e z).mp hz
  obtain ⟨hA, hB, _⟩ := quadratic_coefficients_zero_of_three_roots
    (conj (e.val.symm discZero : ℂ)) ((discAutCircle e : ℂ) - 1)
    (-(discAutCircle e : ℂ) * (e.val.symm discZero : ℂ)) (x : ℂ) (y : ℂ) (z : ℂ)
    (fun h => hxy (Subtype.ext h)) (fun h => hxz (Subtype.ext h))
    (fun h => hyz (Subtype.ext h))
    (by simpa [discAutFixedEquation, sub_eq_add_neg] using hx')
    (by simpa [discAutFixedEquation, sub_eq_add_neg] using hy')
    (by simpa [discAutFixedEquation, sub_eq_add_neg] using hz')
  have ha : (e.val.symm discZero : ℂ) = 0 := by
    simpa using congrArg conj hA
  have hu : (discAutCircle e : ℂ) = 1 := sub_eq_zero.mp hB
  apply Subtype.ext
  apply Homeomorph.ext
  intro w
  apply Subtype.ext
  change (e.val w : ℂ) = (w : ℂ)
  rw [discAutCircle_spec, ha, hu]
  simp

/-- There cannot be three distinct boundary fixed points of a nonidentity automorphism. -/
theorem discBoundaryFixedPoints_no_three_distinct (e : DiscAut) (he : e ≠ 1)
    (x y z : ClosedDisc) (hx : x ∈ discBoundaryFixedPoints e)
    (hy : y ∈ discBoundaryFixedPoints e) (hz : z ∈ discBoundaryFixedPoints e) :
    x = y ∨ x = z ∨ y = z := by
  by_contra h
  push Not at h
  exact he (discAut_eq_one_of_three_closed_fixed_points e x y z h.1 h.2.1 h.2.2 hx.2 hy.2 hz.2)

end MCWDClassification
