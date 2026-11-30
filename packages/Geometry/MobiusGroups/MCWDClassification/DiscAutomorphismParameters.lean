module
public import MCWDClassification.DiscAutomorphismClassification

@[expose] public section
open Set Function Metric
open scoped Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The centre parameter is continuous in the auxiliary automorphism topology. -/
theorem continuous_discAut_center :
    Continuous (fun e : DiscAut => e.val.symm discZero) :=
  (show Continuous (fun f : C(unitDisc, unitDisc) => f discZero) from
    continuous_eval_const discZero).comp continuous_discAut_inverse

/-- The rotation parameter in the standard form is unique. -/
theorem discAut_standard_form_unique (e : DiscAut) :
    ∃! u : Circle, ∀ z : unitDisc,
      (e.val z : ℂ) = (u : ℂ) *
        (((z : ℂ) - (e.val.symm discZero : ℂ)) /
          (1 - conj (e.val.symm discZero : ℂ) * (z : ℂ))) := by
  obtain ⟨u, hu⟩ := discAut_standard_form e
  refine ⟨u, hu, ?_⟩
  intro v hv
  let q : unitDisc := ⟨(1 : ℂ) / 2, by
    change (1 : ℂ) / 2 ∈ ball (0 : ℂ) 1
    norm_num [mem_ball_zero_iff, norm_div]⟩
  let b : unitDisc := e.val.symm q
  let R : ℂ := ((b : ℂ) - (e.val.symm discZero : ℂ)) /
    (1 - conj (e.val.symm discZero : ℂ) * (b : ℂ))
  have hprod : (u : ℂ) * R ≠ 0 := by
    rw [← hu b]
    change (e.val (e.val.symm q) : ℂ) ≠ 0
    simp only [Homeomorph.apply_symm_apply]
    norm_num [q]
  have hR : R ≠ 0 := by
    intro h
    exact hprod (by rw [h, mul_zero])
  apply Subtype.ext
  exact mul_right_cancel₀ hR ((hv b).symm.trans (hu b))

/-- The denominator stays uniformly away from zero on the closed disc.
This estimate is for the topology comparison; the centre is strictly interior. -/
theorem discAut_denominator_lower_bound (a z : ℂ) (hz : ‖z‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - conj a * z‖ := by
  have hm : ‖conj a * z‖ ≤ ‖a‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg a) hz
  have ht := norm_sub_norm_le (1 : ℂ) (conj a * z)
  rw [norm_one] at ht
  linarith

end MCWDClassification

