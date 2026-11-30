module
public import MCWDClassification.TranslationGroupEquivalence
public import MCWDClassification.DiscreteTranslationGroups

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A closed nondiscrete subgroup of real translations is the full group. -/
theorem closed_nondiscrete_real_translation_subgroup_eq_top
    (S : Subgroup (Multiplicative ℝ)) (hc : IsClosed (S : Set (Multiplicative ℝ)))
    (hn : ¬ DiscreteTopology S) : S = ⊤ := by
  let : OrderTopology (Multiplicative ℝ) := inferInstanceAs (OrderTopology ℝ)
  rcases S.dense_or_cyclic with hd | ⟨a, ha⟩
  · apply SetLike.coe_injective
    change (S : Set (Multiplicative ℝ)) = Set.univ
    rw [← hc.closure_eq]
    exact dense_iff_closure_eq.mp hd
  · rw [← Subgroup.zpowers_eq_closure] at ha
    subst S
    exact False.elim (hn inferInstance)

/-- Within a full translation group, a closed nondiscrete subgroup is
already the whole group. This is the fullness step in the continuous
one-parameter classification after the conformal coordinate is constructed. -/
theorem closed_nondiscrete_translation_subgroup_eq_top
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (h : ConformallyConjugateToTranslations H Ω)
    (S : ClosedSubgroup H) (hn : ¬ DiscreteTopology S) : S.toSubgroup = ⊤ := by
  obtain ⟨e, he, hi⟩ := translation_group_topologicalEquiv H Ω h
  let E : H ≃ₜ Multiplicative ℝ :=
    { toEquiv := e.toEquiv, continuous_toFun := he, continuous_invFun := hi }
  let M : Subgroup (Multiplicative ℝ) := S.toSubgroup.map e.toMonoidHom
  let eS : S ≃* M := e.subgroupMap S.toSubgroup
  let ES : S ≃ₜ M :=
    { toEquiv := eS.toEquiv
      continuous_toFun := (he.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hi.comp continuous_subtype_val).subtype_mk _ }
  have hM : (M : Set (Multiplicative ℝ)) = E '' (S : Set H) := by
    ext y
    rfl
  have hc : IsClosed (M : Set (Multiplicative ℝ)) := by
    rw [hM]
    exact E.isClosedMap _ S.isClosed'
  have hnd : ¬ DiscreteTopology M := fun hd => hn (ES.discreteTopology_iff.mpr hd)
  have htop := closed_nondiscrete_real_translation_subgroup_eq_top M hc hnd
  apply top_unique
  intro x hx
  have hm : e x ∈ M := by rw [htop]; trivial
  obtain ⟨y, hy, heq⟩ := Subgroup.mem_map.mp hm
  exact (e.injective heq) ▸ hy

end MCWDClassification
