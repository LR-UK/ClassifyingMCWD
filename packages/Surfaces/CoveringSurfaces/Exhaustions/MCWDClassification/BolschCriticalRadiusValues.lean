module
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MCWDClassification

/-- The needed one-dimensional critical-value null-set statement is a direct
application of Mathlib's existing fixed-dimension Sard theorem. The domain
need not be measurable and no injectivity hypothesis is introduced. This is
an input for choosing transverse radii in local boundary charts. -/
theorem bolsch_real_critical_values_null {ψ g : ℝ → ℝ} (T : Set ℝ)
    (hψ : ∀ t ∈ T, HasDerivWithinAt ψ (g t) T t) :
    volume (ψ '' {t ∈ T | g t = 0}) = 0 := by
  let S := {t ∈ T | g t = 0}
  have hs : S ⊆ T := fun _ hx => hx.1
  have hd (t : ℝ) (ht : t ∈ S) :
      HasFDerivWithinAt ψ (0 : ℝ →L[ℝ] ℝ) S t := by
    have hh : HasDerivWithinAt ψ 0 S t := by
      simpa only [ht.2] using (hψ t ht.1).mono hs
    simpa using hh.hasFDerivWithinAt
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hd (fun _ _ => by simp)

/-- Countably many one-dimensional boundary charts have a single null set
of critical parameter values. This theorem does not assume the existence
of the actual analytic boundary-chart atlas, which remains an application
obligation. -/
theorem bolsch_countable_real_critical_values_null (ψ g : ℕ → ℝ → ℝ)
    (T : ℕ → Set ℝ)
    (hψ : ∀ n t, t ∈ T n → HasDerivWithinAt (ψ n) (g n t) (T n) t) :
    volume (⋃ n : ℕ, ψ n '' {t ∈ T n | g n t = 0}) = 0 := by
  apply measure_iUnion_null
  intro n
  exact bolsch_real_critical_values_null (T n) (hψ n)

end MCWDClassification
