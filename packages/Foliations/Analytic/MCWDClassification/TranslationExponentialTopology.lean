module
public import MCWDClassification.TranslationExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
open Set Topology
noncomputable section
namespace MCWDClassification

/-- The exponential quotient coordinate is holomorphic on the whole plane. -/
theorem differentiable_translationExp (t : ℝ) : Differentiable ℂ (translationExp t) :=
  Complex.differentiable_exp.comp
    ((differentiable_const (((2 * Real.pi / t : ℝ) : ℂ) * Complex.I)).mul differentiable_id)

/-- Continuity of the exponential quotient coordinate. -/
theorem continuous_translationExp (t : ℝ) : Continuous (translationExp t) :=
  (differentiable_translationExp t).continuous

/-- A nonzero period makes the scaling invertible, so the exponential
coordinate is open. This is needed for the quotient topology, not just the
set-theoretic description of annulus points. -/
theorem isOpenMap_translationExp (t : ℝ) (ht : t ≠ 0) : IsOpenMap (translationExp t) := by
  let c : ℂ := ((2 * Real.pi / t : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht))
    Complex.I_ne_zero
  exact Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ c hc).isOpenMap

end MCWDClassification
