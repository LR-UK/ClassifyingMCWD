module
public import MCWDClassification.DiscAutomorphismDerivative

@[expose] public section
open Set Function Metric Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Change from standard centre coordinates to value-at-zero coordinates. -/
def discValueCircleChange : (Circle × unitDisc) ≃ₜ (unitDisc × Circle) where
  toFun p := (discRotation (-(p.1 : ℂ)) (by simp) p.2, p.1)
  invFun p := (p.2, discRotation (-(p.2 : ℂ)⁻¹) (by simp) p.1)
  left_inv := by
    intro p
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (-(p.1 : ℂ)⁻¹) * (-(p.1 : ℂ) * (p.2 : ℂ)) = (p.2 : ℂ)
      simp [← mul_assoc, p.1.coe_ne_zero]
  right_inv := by
    intro p
    apply Prod.ext
    · apply Subtype.ext
      change (-(p.2 : ℂ)) * (-(p.2 : ℂ)⁻¹ * (p.1 : ℂ)) = (p.1 : ℂ)
      simp [← mul_assoc, p.2.coe_ne_zero]
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk _ continuous_fst
    apply continuous_induced_rng.mpr
    change Continuous (fun p : Circle × unitDisc => -(p.1 : ℂ) * (p.2 : ℂ))
    fun_prop
  continuous_invFun := by
    apply Continuous.prodMk continuous_snd
    apply continuous_induced_rng.mpr
    change Continuous (fun p : unitDisc × Circle => -(p.2 : ℂ)⁻¹ * (p.1 : ℂ))
    apply Continuous.mul
    · apply Continuous.neg
      apply Continuous.inv₀
      · fun_prop
      · intro p
        exact p.2.coe_ne_zero
    · fun_prop

/-- The manuscript's value-at-zero and derivative-direction coordinates. -/
def discAutValueDirectionHomeomorph : DiscAut ≃ₜ unitDisc × Circle :=
  discAutParameterHomeomorph.trans discValueCircleChange

theorem discAutValueDirectionHomeomorph_apply (e : DiscAut) :
    discAutValueDirectionHomeomorph e = (e.val discZero, discAutCircle e) := by
  apply Prod.ext
  · apply Subtype.ext
    have h := discAutCircle_spec e discZero
    change -(discAutCircle e : ℂ) * (e.val.symm discZero : ℂ) = (e.val discZero : ℂ)
    simpa only [discZero, mul_zero, sub_zero, div_one, zero_sub, mul_neg, neg_mul] using h.symm
  · rfl

/-- The second coordinate is the derivative normalized to lie on the circle. -/
theorem discAutValueDirectionHomeomorph_snd (e : DiscAut) :
    ((discAutValueDirectionHomeomorph e).2 : ℂ) =
      deriv (planeExtension (fun z => (e.val z : ℂ))) 0 /
        (‖deriv (planeExtension (fun z => (e.val z : ℂ))) 0‖ : ℂ) :=
  (discAut_normalized_deriv_zero e).symm

end MCWDClassification
