module
public import MCWDClassification.AffineHalfPlane
public import MCWDClassification.DiscAutomorphismClosedAction

@[expose] public section
open Set Metric
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- Rational coefficient calculation for a disc Möbius map fixing 1. -/
theorem cayley_fixed_one_affine_identity (u c v z : ℂ)
    (hfix : u * (1 - c) = 1 - v)
    (hs : 1 - v * z ≠ 0)
    (hz : 1 - z ≠ 0) (hd : 1 + u * c ≠ 0) :
    RiemannDynamics.cayleyToHalfPlane (u * ((z - c) / (1 - v * z))) =
      ((1 - u * c + u - v) / (2 * (1 + u * c))) *
        RiemannDynamics.cayleyToHalfPlane z +
      Complex.I * (1 - u * c - u + v) / (2 * (1 + u * c)) := by
  have hv : v = 1 - u + u * c := by linear_combination hfix
  have hn : 1 + u * ((z - c) / (1 - v * z)) =
      (1 - v * z + u * (z - c)) / (1 - v * z) := by
    rw [add_div, div_self hs, mul_div_assoc]
  have hden : 1 - u * ((z - c) / (1 - v * z)) =
      ((1 + u * c) * (1 - z)) / (1 - v * z) := by
    calc
      _ = (1 - v * z - u * (z - c)) / (1 - v * z) := by
        rw [sub_div (1 - v * z) (u * (z - c)), div_self hs, mul_div_assoc]
      _ = _ := by congr 1; rw [hv]; ring
  unfold RiemannDynamics.cayleyToHalfPlane
  rw [hn, hden, mul_div_assoc, div_div_div_cancel_right₀ hs]
  field_simp [hz, hd]
  rw [hv]
  ring

end MCWDClassification


