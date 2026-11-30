module
public import MCWDClassification.ClosedTranslationSubgroups

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Ambient version of the fullness step: a closed nondiscrete group of
disc automorphisms contained in a full translation group is that group. -/
theorem closed_nondiscrete_subgroup_eq_of_le_translation_group
    (H K : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (hKH : K.toSubgroup ≤ H.toSubgroup) (hK : ¬ DiscreteTopology K) : K = H := by
  let S : ClosedSubgroup H :=
    { toSubgroup := K.toSubgroup.subgroupOf H.toSubgroup
      isClosed' := K.isClosed'.preimage continuous_subtype_val }
  let e : S ≃* K := Subgroup.subgroupOfEquivOfLe hKH
  let E : S ≃ₜ K :=
    { toEquiv := e.toEquiv
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hS : ¬ DiscreteTopology S := fun hd => hK (E.discreteTopology_iff.mp hd)
  have htop := closed_nondiscrete_translation_subgroup_eq_top H Ω hH S hS
  apply le_antisymm
  · exact hKH
  · intro g hg
    have hm : (⟨g, hg⟩ : H) ∈ S.toSubgroup := by rw [htop]; trivial
    exact hm

/-- Once the shared-fixed-point classification embeds a nondiscrete limit
in an ambient translation model, fullness gives the required conjugacy. -/
theorem conjugateToTranslations_of_closed_nondiscrete_subgroup
    (H K : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (hKH : K.toSubgroup ≤ H.toSubgroup) (hK : ¬ DiscreteTopology K) :
    ConformallyConjugateToTranslations K Ω := by
  rw [closed_nondiscrete_subgroup_eq_of_le_translation_group H K Ω hH hKH hK]
  exact hH

end MCWDClassification
