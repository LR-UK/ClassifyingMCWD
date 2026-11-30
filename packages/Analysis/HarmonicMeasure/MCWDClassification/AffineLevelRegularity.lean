module
public import MCWDClassification.NonconstantAffineLevels
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A nonzero affine change of a real-valued coordinate preserves
nonvanishing of its derivative. Applied in a surface chart, this transfers
regularity between the harmonic coordinates with identical level sets. -/
theorem fderiv_ne_zero_of_nonzero_affine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E → ℝ) (a b : ℝ) (ha : a ≠ 0)
    (h : ∀ x, v x = a * u x + b) (x : E) (hu : fderiv ℝ u x ≠ 0) :
    fderiv ℝ v x ≠ 0 := by
  have hd : DifferentiableAt ℝ u x := by
    by_contra hn
    exact hu (fderiv_zero_of_not_differentiableAt hn)
  have he : v = fun y => a * u y + b := funext h
  rw [he, fderiv_add_const, fderiv_const_mul hd]
  exact smul_ne_zero ha hu

end MCWDClassification
