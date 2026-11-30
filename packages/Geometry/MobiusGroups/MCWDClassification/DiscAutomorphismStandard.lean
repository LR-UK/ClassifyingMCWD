module
public import MCWDClassification.DiscAutomorphismUniformModel

@[expose] public section
open Set Function Metric Topology
open scoped Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

def discNeg (a : unitDisc) : unitDisc := ⟨-(a : ℂ), by
  change -(a : ℂ) ∈ ball (0 : ℂ) 1
  simpa only [mem_ball_zero_iff, norm_neg] using (mem_ball_zero_iff.mp a.property)⟩

/-- Standard automorphisms, built from the existing BoundedWanderingDomains
Mobius homeomorphisms and the rotations already used in preferred lifts. -/
def discStandardAut (u : Circle) (a : unitDisc) : DiscAut := by
  let E := (discMobiusHomeomorph a).symm.trans (discRotationHomeomorph u u.norm_coe)
  refine ⟨E, ?_, ?_⟩
  · change MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (discRotation u u.norm_coe ∘ discMobiusFromZero (discNeg a))
    exact (discRotation_holomorphic u u.norm_coe).comp (discMobiusFromZero_holomorphic _)
  · change MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (discMobiusFromZero a ∘ discRotation (u : ℂ)⁻¹ (by simp))
    exact (discMobiusFromZero_holomorphic a).comp (discRotation_holomorphic _ _)

theorem discStandardAut_formula (u : Circle) (a z : unitDisc) :
    ((discStandardAut u a).val z : ℂ) =
      (u : ℂ) * (((z : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * (z : ℂ))) := by
  change (u : ℂ) * RiemannDynamics.mobiusDisk (- -(a : ℂ)) z = _
  simp only [neg_neg, RiemannDynamics.mobiusDisk]

theorem discStandardAut_center (u : Circle) (a : unitDisc) :
    (discStandardAut u a).val.symm discZero = a := by
  apply (discStandardAut u a).val.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  simp only [discStandardAut_formula, sub_self, zero_div, mul_zero]
  rfl

theorem discStandardAut_circle (u : Circle) (a : unitDisc) :
    discAutCircle (discStandardAut u a) = u := by
  obtain ⟨v, hv, hunique⟩ := discAut_standard_form_unique (discStandardAut u a)
  have hu : ∀ z : unitDisc,
      ((discStandardAut u a).val z : ℂ) = (u : ℂ) *
        (((z : ℂ) - ((discStandardAut u a).val.symm discZero : ℂ)) /
          (1 - conj ((discStandardAut u a).val.symm discZero : ℂ) * (z : ℂ))) := by
    intro z
    rw [discStandardAut_center]
    exact discStandardAut_formula u a z
  exact (hunique _ (discAutCircle_spec _)).trans (hunique u hu).symm

theorem discStandardAut_parameters (e : DiscAut) :
    discStandardAut (discAutCircle e) (e.val.symm discZero) = e := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  rw [discStandardAut_formula]
  exact (discAutCircle_spec e z).symm

/-- A bijective disc-and-circle parameterisation; continuity is proved separately. -/
def discAutParameterEquiv : DiscAut ≃ Circle × unitDisc where
  toFun e := (discAutCircle e, e.val.symm discZero)
  invFun p := discStandardAut p.1 p.2
  left_inv := discStandardAut_parameters
  right_inv := fun p => Prod.ext (discStandardAut_circle p.1 p.2) (discStandardAut_center p.1 p.2)

end MCWDClassification
