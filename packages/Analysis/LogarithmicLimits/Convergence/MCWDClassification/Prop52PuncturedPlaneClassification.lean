module
public import MCWDClassification.Prop52PuncturedPlaneExpLifts
public import Mathlib.Algebra.Group.Int.Units

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Complex AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- An affine exponential lift descending through exp has integral slope.
This is the actual exp-period identity, not an assumed winding parameter. -/
theorem affine_exp_slope_int
    (f : ℂ → ℂ) (a b : ℂ)
    (hfac : ∀ z, Complex.exp (a * z + b) = f (Complex.exp z)) :
    ∃ k : ℤ, a = (k : ℂ) := by
  let P : ℂ := 2 * Real.pi * Complex.I
  have hP : Complex.exp P = 1 := by simp [P]
  have hPn : P ≠ 0 := by
    dsimp [P]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hperiod : Complex.exp (a * P + b) = Complex.exp b := by
    rw [hfac P, hP]
    simpa only [mul_zero, zero_add, Complex.exp_zero] using (hfac 0).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hperiod
  refine ⟨k, mul_right_cancel₀ hPn ?_⟩
  change a * P + b = b + (k : ℂ) * P at hk
  linear_combination hk

/-- A nonvanishing injective holomorphic map of C* is either az or a/z.
Surjectivity, a holomorphic inverse and its two ENTIRE exponential lifts
are all proved before the affine classifications are applied. No inverse,
covering or classification conclusion is an input. -/
theorem univalent_nonvanishing_punctured_plane_classification
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (hi : InjOn f ({0}ᶜ : Set ℂ)) (hne : ∀ z, z ≠ 0 → f z ≠ 0) :
    ∃ A : ℂ, A ≠ 0 ∧
      ((∀ z, z ≠ 0 → f z = A * z) ∨ (∀ z, z ≠ 0 → f z = A / z)) := by
  obtain ⟨k, hk, hkne, hleft, hright⟩ :=
    exists_holomorphic_inverse_univalent_nonvanishing_punctured_plane f hf hi hne
  have hF : Differentiable ℂ (fun z => f (Complex.exp z)) := by
    intro z
    exact (hf.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds
      (Complex.exp_ne_zero z))).comp z (Complex.differentiable_exp z)
  have hK : Differentiable ℂ (fun z => k (Complex.exp z)) := by
    intro z
    exact (hk.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds
      (Complex.exp_ne_zero z))).comp z (Complex.differentiable_exp z)
  obtain ⟨L, hLd, hLexp⟩ := exists_entire_exp_lift_of_nonvanishing_entire
    (fun z => f (Complex.exp z)) hF (fun z => hne _ (Complex.exp_ne_zero z))
  obtain ⟨M, hMd, hMexp⟩ := exists_entire_exp_lift_of_nonvanishing_entire
    (fun z => k (Complex.exp z)) hK (fun z => hkne _ (Complex.exp_ne_zero z))
  have hML (z : ℂ) : Complex.exp (M (L z)) = Complex.exp z := by
    rw [hMexp, hLexp]
    exact hleft _ (Complex.exp_ne_zero z)
  have hLM (z : ℂ) : Complex.exp (L (M z)) = Complex.exp z := by
    rw [hLexp, hMexp]
    exact hright _ (Complex.exp_ne_zero z)
  have hLi := injective_of_continuous_exp_left_inverse L M hLd.continuous hMd.continuous hML
  have hMi := injective_of_continuous_exp_left_inverse M L hMd.continuous hLd.continuous hLM
  obtain ⟨a, b, _, hLf⟩ := External.RiemannDynamics.eq_affine_of_differentiable_of_injective hLd hLi
  obtain ⟨s, c, _, hMf⟩ := External.RiemannDynamics.eq_affine_of_differentiable_of_injective hMd hMi
  have hd : Complex.exp (M (L 0)) = 1 := by simpa using hML 0
  have hcomp : M ∘ L = fun z => z + M (L 0) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (hMd.continuous.comp hLd.continuous)
      (continuous_id.add continuous_const) ?_ (0 : ℂ) (by simp)
    funext z
    apply Subtype.ext
    change Complex.exp (M (L z)) = Complex.exp (z + M (L 0))
    rw [hML, Complex.exp_add, hd, mul_one]
  have hsa : s * a = 1 := by
    have he := congrFun hcomp 1
    simp only [comp_apply, hLf, hMf, mul_one, mul_zero, zero_add] at he
    linear_combination he
  obtain ⟨j, hj⟩ := affine_exp_slope_int f a b (by intro z; simpa only [hLf] using hLexp z)
  obtain ⟨l, hl⟩ := affine_exp_slope_int k s c (by intro z; simpa only [hMf] using hMexp z)
  have hlj : l * j = 1 := by
    have he : (l : ℂ) * (j : ℂ) = 1 := by simpa only [hj, hl] using hsa
    exact_mod_cast he
  have hjcases : j = 1 ∨ j = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm] using hlj)
  refine ⟨Complex.exp b, Complex.exp_ne_zero _, ?_⟩
  have hvalue (z : ℂ) (hz : z ≠ 0) : f z = Complex.exp (a * Complex.log z + b) := by
    have he := hLexp (Complex.log z)
    simpa only [hLf, Complex.exp_log hz] using he.symm
  rcases hjcases with hj1 | hj1
  · have ha : a = 1 := by simpa only [hj1, Int.cast_one] using hj
    refine Or.inl (fun z hz => ?_)
    rw [hvalue z hz, ha, one_mul, Complex.exp_add, Complex.exp_log hz]
    ring
  · have ha : a = -1 := by simpa only [hj1, Int.cast_neg, Int.cast_one] using hj
    refine Or.inr (fun z hz => ?_)
    rw [hvalue z hz, ha, neg_one_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_log hz]
    simp only [div_eq_mul_inv, mul_comm]

/-- Fixing1 removes the free scalar in the punctured-plane classification.
The two orientations remain explicit until essential winding chooses one. -/
theorem normalized_univalent_nonvanishing_punctured_plane_classification
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (hi : InjOn f ({0}ᶜ : Set ℂ)) (hne : ∀ z, z ≠ 0 → f z ≠ 0) (h1 : f 1 = 1) :
    (∀ z, z ≠ 0 → f z = z) ∨ (∀ z, z ≠ 0 → f z = z⁻¹) := by
  obtain ⟨A, _, hform | hform⟩ := univalent_nonvanishing_punctured_plane_classification f hf hi hne
  · have hA : A = 1 := by simpa only [mul_one, h1] using (hform 1 one_ne_zero).symm
    exact Or.inl (fun z hz => by simpa only [hA, one_mul] using hform z hz)
  · have hA : A = 1 := by simpa only [div_one, h1] using (hform 1 one_ne_zero).symm
    exact Or.inr (fun z hz => by simpa only [hA, one_div] using hform z hz)

end MCWDClassification
