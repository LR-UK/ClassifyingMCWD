module
public import MCWDClassification.DiscCentreQuadratic

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Rational form of a finite sum of hyperbolic cosines of distances. -/
def discCentreEnergy (A C D : ℝ) (z : unitDisc) : ℝ :=
  discCentreQuadratic A A C D (z : ℂ) / (1 - ‖(z : ℂ)‖ ^ 2)

/-- Clearing the positive denominator turns an energy level into a quadratic. -/
theorem discCentreEnergy_level (A C D m : ℝ) (z : unitDisc) :
    discCentreQuadratic (A - m) (A + m) C D (z : ℂ) =
      (1 - ‖(z : ℂ)‖ ^ 2) * (discCentreEnergy A C D z - m) := by
  have hz : ‖(z : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using z.property
  have hd : 1 - ‖(z : ℂ)‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (z : ℂ)]
  unfold discCentreEnergy discCentreQuadratic
  field_simp
  ring

/-- A nonnegative energy with positive radial coefficient has at most one
minimizer. Existence is a separate compactness question. -/
theorem discCentreEnergy_unique_minimizer (A C D : ℝ) (hA : 0 < A)
    (hpos : ∀ z : unitDisc, 0 ≤ discCentreEnergy A C D z)
    (a b : unitDisc)
    (ha : ∀ z, discCentreEnergy A C D a ≤ discCentreEnergy A C D z)
    (hb : ∀ z, discCentreEnergy A C D b ≤ discCentreEnergy A C D z) : a = b := by
  let m := discCentreEnergy A C D a
  have hm : 0 ≤ m := hpos a
  have heq : discCentreEnergy A C D b = m := le_antisymm (hb a) (ha b)
  apply discCentreQuadratic_unique_zero (A - m) (A + m) C D (by linarith)
  · intro z
    rw [discCentreEnergy_level]
    have hz : ‖(z : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using z.property
    exact mul_nonneg (by nlinarith [norm_nonneg (z : ℂ)]) (sub_nonneg.mpr (ha z))
  · rw [discCentreEnergy_level]
    simp [m]
  · rw [discCentreEnergy_level, heq, sub_self, mul_zero]

end MCWDClassification
