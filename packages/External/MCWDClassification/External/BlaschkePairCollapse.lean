module
public import FunctionTheory.Conformal.BlaschkeDiscMap

@[expose] public section

/-!
# A finite Blaschke product collapsing two disc points

This reusable degree-two construction is used for the dense grand-orbit
example in Wandering Dynamics.
-/

open Set Metric

namespace FunctionTheory.FiniteBlaschkeProduct

set_option autoImplicit false

/-- The degree-two product with prescribed zeros at two points of the
unit disc. The zeros may coincide. -/
noncomputable def collapsePair
    (u v : ball (0 : ℂ) 1) : FiniteBlaschkeProduct where
  degreePred := 1
  zero := fun i => if i = 0 then u else v
  zero_lt_one := by
    intro i
    by_cases hi : i = 0
    · simpa [hi] using (mem_ball_zero_iff.mp u.property)
    · simpa [hi] using (mem_ball_zero_iff.mp v.property)
  phase := 1
  norm_phase := by simp

@[simp] theorem collapsePair_eval_left
    (u v : ball (0 : ℂ) 1) :
    (collapsePair u v).eval u = 0 := by
  simpa [collapsePair] using (collapsePair u v).eval_zero (0 : Fin 2)

@[simp] theorem collapsePair_eval_right
    (u v : ball (0 : ℂ) 1) :
    (collapsePair u v).eval v = 0 := by
  simpa [collapsePair] using (collapsePair u v).eval_zero (1 : Fin 2)

theorem collapsePair_discMap_eq
    (u v : ball (0 : ℂ) 1) :
    (collapsePair u v).discMap u = (collapsePair u v).discMap v := by
  apply Subtype.ext
  simp

end FunctionTheory.FiniteBlaschkeProduct
