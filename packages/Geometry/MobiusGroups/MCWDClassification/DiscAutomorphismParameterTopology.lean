module
public import MCWDClassification.DiscAutomorphismStandard

@[expose] public section
open Set Function Metric Topology
open scoped Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

theorem continuous_discStandardAut_forward :
    Continuous (fun p : (Circle × unitDisc) × unitDisc =>
      (discStandardAut p.1.1 p.1.2).val p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : (Circle × unitDisc) × unitDisc =>
    ((discStandardAut p.1.1 p.1.2).val p.2 : ℂ))
  simp_rw [discStandardAut_formula]
  apply Continuous.mul
  · fun_prop
  · apply Continuous.div
    · fun_prop
    · fun_prop
    · intro p
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_lt_one
        (mem_ball_zero_iff.mp p.2.property) (mem_ball_zero_iff.mp p.1.2.property)

theorem continuous_discStandardAut_inverse :
    Continuous (fun p : (Circle × unitDisc) × unitDisc =>
      (discStandardAut p.1.1 p.1.2).val.symm p.2) := by
  have hr : Continuous (fun p : (Circle × unitDisc) × unitDisc =>
      discRotation (p.1.1 : ℂ)⁻¹ (by simp) p.2) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : (Circle × unitDisc) × unitDisc =>
      (p.1.1 : ℂ)⁻¹ * (p.2 : ℂ))
    apply Continuous.mul
    · apply Continuous.inv₀
      · fun_prop
      · intro p
        exact p.1.1.coe_ne_zero
    · fun_prop
  exact discMobiusFromZero_continuous.comp
    ((continuous_snd.comp continuous_fst).prodMk hr)

/-- Both maps in the compact-open representation depend continuously on parameters. -/
theorem continuous_discStandardAut :
    Continuous (fun p : Circle × unitDisc => discStandardAut p.1 p.2) := by
  apply discAutMaps_isInducing.continuous_iff.mpr
  exact (ContinuousMap.continuous_of_continuous_uncurry
    (fun p : Circle × unitDisc => discAutForward (discStandardAut p.1 p.2))
    continuous_discStandardAut_forward).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun p : Circle × unitDisc => discAutInverse (discStandardAut p.1 p.2))
      continuous_discStandardAut_inverse)

/-- Standard coordinates using the circle factor and inverse image of zero.
The separate value-and-derivative coordinate formula in the manuscript is not asserted here. -/
def discAutParameterHomeomorph : DiscAut ≃ₜ Circle × unitDisc where
  toEquiv := discAutParameterEquiv
  continuous_toFun := continuous_discAutCircle.prodMk continuous_discAut_center
  continuous_invFun := continuous_discStandardAut

instance discAutLocallyCompactSpace : LocallyCompactSpace DiscAut :=
  discAutParameterHomeomorph.isOpenEmbedding.locallyCompactSpace

instance discAutSecondCountableTopology : SecondCountableTopology DiscAut :=
  discAutParameterHomeomorph.isEmbedding.secondCountableTopology

end MCWDClassification
