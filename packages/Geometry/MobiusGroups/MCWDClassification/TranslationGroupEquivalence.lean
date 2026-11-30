module
public import MCWDClassification.TranslationTopology

@[expose] public section
open Set Metric Function Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The group identification with real translations at source line 796 is
an isomorphism of topological groups, so discreteness can be transported. -/
theorem translation_group_topologicalEquiv (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (h : ConformallyConjugateToTranslations H Ω) :
    ∃ e : H ≃* Multiplicative ℝ, Continuous e ∧ Continuous e.symm := by
  obtain ⟨φ, ψ, hφ, hψ, hmap, _, hleft, _, ht, hfull⟩ := h
  have hinj : Set.InjOn φ (ball (0 : ℂ) 1) := by
    intro x hx y hy he
    exact (hleft x hx).symm.trans ((congrArg ψ he).trans (hleft y hy))
  let f := translationParameterHom H φ ht
  have hsurj : Surjective f := by
    intro t
    obtain ⟨γ, hγ, hparam⟩ := hfull (Multiplicative.toAdd t)
    refine ⟨⟨γ, hγ⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    change translationParameter φ γ = Multiplicative.toAdd t
    unfold translationParameter
    rw [hparam discZero]
    simp
  let e : H ≃* Multiplicative ℝ := MulEquiv.ofBijective f
    ⟨translationParameterHom_injective H φ hinj ht, hsurj⟩
  refine ⟨e, ?_, ?_⟩
  · exact continuous_ofAdd.comp
      ((continuous_translationParameter φ hφ.continuousOn).comp continuous_subtype_val)
  · have he (t : Multiplicative ℝ) :
        translationParameter φ (e.symm t).val = Multiplicative.toAdd t := by
      have ht' := congrArg Multiplicative.toAdd (e.apply_symm_apply t)
      exact ht'
    have hparam (t : Multiplicative ℝ) (z : unitDisc) :
        φ ((e.symm t).val.val z : ℂ) = φ (z : ℂ) + ((Multiplicative.toAdd t : ℝ) : ℂ) := by
      rw [translationParameter_spec φ (e.symm t).val
        (ht (e.symm t).val (e.symm t).property) z, he t]
    exact (continuous_translationFamily φ ψ Ω hφ.continuousOn hψ.continuousOn hmap hleft
        (fun t => (e.symm t).val) Multiplicative.toAdd continuous_toAdd hparam).subtype_mk _

end MCWDClassification
