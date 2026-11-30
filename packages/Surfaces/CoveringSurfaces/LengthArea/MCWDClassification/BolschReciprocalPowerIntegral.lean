module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MCWDClassification

/-- The reciprocal-power substitution in Bolsch, Lemma3 (printed p551).
Only absolute continuity is required; the integral primitive used there is
not assumed to have a continuous derivative. The source exponents3/2 and
-1/2 are retained. -/
theorem bolsch_integral_deriv_div_rpow {J : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hJ : AbsolutelyContinuousOnInterval J a b)
    (hmono : MonotoneOn J (Icc a b)) (hpos : 0 < J a) :
    (∫ t in a..b, deriv J t / (J t) ^ (3 / 2 : ℝ)) =
      2 * ((J a) ^ (-1 / 2 : ℝ) - (J b) ^ (-1 / 2 : ℝ)) := by
  have hJa : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hJb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hJpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < J x :=
    lt_of_lt_of_le hpos (hmono hJa hx hx.1)
  let Q : ℝ → ℝ := fun y => -2 * y ^ (-1 / 2 : ℝ)
  have hQ : ContDiffOn ℝ 1 Q (Icc (J a) (J b)) := by
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le hpos hy.1
    exact (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne hypos.ne')).contDiffWithinAt
  obtain ⟨K, hK⟩ := hQ.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have hmap : MapsTo J (uIcc a b) (Icc (J a) (J b)) := by
    rw [uIcc_of_le hab]
    intro x hx
    exact ⟨hmono hJa hx hx.1, hmono hx hJb hx.2⟩
  have hcomp : AbsolutelyContinuousOnInterval (Q ∘ J) a b :=
    hK.comp_absolutelyContinuousOnInterval hmap hJ
  have hderiv : ∀ᵐ x : ℝ, x ∈ uIcc a b →
      deriv (Q ∘ J) x = deriv J x / (J x) ^ (3 / 2 : ℝ) := by
    filter_upwards [hJ.ae_differentiableAt] with x hx hxmem
    have hxIcc : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hxmem
    have hxpos := hJpos x hxIcc
    have hd := ((hx hxmem).hasDerivAt.rpow_const
      (p := (-1 / 2 : ℝ)) (Or.inl hxpos.ne')).const_mul (-2)
    have he : (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    have hd' := hd.deriv
    change deriv (Q ∘ J) x = _ at hd'
    rw [hd', he, Real.rpow_neg hxpos.le]
    ring
  calc
    _ = ∫ t in a..b, deriv (Q ∘ J) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv] with x hx hxmem
      exact (hx (uIoc_subset_uIcc hxmem)).symm
    _ = Q (J b) - Q (J a) := hcomp.integral_deriv_eq_sub
    _ = _ := by dsimp [Q]; ring

/-- Bolsch's reciprocal-power integral has a bound independent of the right
endpoint. This is the finite-interval form of the convergent improper upper
integral in the source proof. -/
theorem bolsch_integral_deriv_div_rpow_le {J : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hJ : AbsolutelyContinuousOnInterval J a b)
    (hmono : MonotoneOn J (Icc a b)) (hpos : 0 < J a) :
    (∫ t in a..b, deriv J t / (J t) ^ (3 / 2 : ℝ)) ≤
      2 * (J a) ^ (-1 / 2 : ℝ) := by
  rw [bolsch_integral_deriv_div_rpow hab hJ hmono hpos]
  have hp := Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le hpos
    (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))) (-1 / 2 : ℝ)
  linarith

end MCWDClassification
