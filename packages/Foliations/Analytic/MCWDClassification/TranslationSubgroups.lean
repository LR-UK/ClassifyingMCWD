module
public import MCWDClassification.TranslationGroupEquivalence
public import MCWDClassification.DiscreteTranslationGroups

@[expose] public section
open Set Metric Function Topology
noncomputable section
namespace MCWDClassification

/-- Transport a subgroup through the topological translation isomorphism.
This is the discrete-subgroup argument in Corollary 4.4, source line 796. -/
theorem discrete_translation_subgroup_isCyclic (H : ClosedSubgroup DiscAut)
    (Ω : Set ℂ) (h : ConformallyConjugateToTranslations H Ω)
    (K : Subgroup H) [DiscreteTopology K] : IsCyclic K := by
  obtain ⟨e, he, hi⟩ := translation_group_topologicalEquiv H Ω h
  let eK : K ≃* K.map e.toMonoidHom := e.subgroupMap K
  let hK : K ≃ₜ K.map e.toMonoidHom :=
    { toEquiv := eK.toEquiv
      continuous_toFun := (he.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hi.comp continuous_subtype_val).subtype_mk _ }
  let : DiscreteTopology (K.map e.toMonoidHom) := hK.discreteTopology_iff.mp inferInstance
  let : OrderTopology (Multiplicative ℝ) := inferInstanceAs (OrderTopology ℝ)
  let : IsCyclic (K.map e.toMonoidHom) := Subgroup.discrete_iff_cyclic.mpr inferInstance
  exact isCyclic_of_injective eK.toMonoidHom eK.injective

end MCWDClassification
