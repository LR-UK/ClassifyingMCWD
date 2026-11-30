module
public import DefinitionSections.SurfaceConformalModels
public import DefinitionSections.Section01
public import MCWDClassification.IntrinsicAnnulusModulus

@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace AreaDeficit.Surfaces
open scoped Manifold ENNReal
namespace MCWDClassificationPalomar

/-- A conformal coordinate with full source is a biholomorphism onto its open target. -/
theorem SurfaceBiholomorphicTo.of_full_coordinate
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (V : Opens ℂ) (e : OpenPartialHomeomorph M ℂ)
    (hs : e.source = univ) (ht : e.target = (V : Set ℂ))
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (hei : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    SurfaceBiholomorphicTo M V := by
  let g : M ≃ₜ V :=
    (((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hs.symm)).trans
      e.toHomeomorphSourceTarget).trans (Homeomorph.setCongr ht)
  refine ⟨g, ?_, ?_⟩
  · apply (mdifferentiable_subtypeVal_comp_iff V _).mp
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e
    simpa only [hs, mdifferentiableOn_univ] using he
  · change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : V => e.symm (x : ℂ))
    intro x
    exact (hei.mdifferentiableAt (by rw [ht]; exact V.isOpen.mem_nhds x.property)).comp x
      ((mdifferentiable_subtype_val V) x)

/-- An implementation round-annulus model supplies the same public conformal model. -/
theorem biholomorphicTo_roundAnnulus_of_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {r : ℝ}
    (h : MCWDClassification.HasConformalRoundAnnulusModel M r) :
    SurfaceBiholomorphicTo M (surfaceRoundAnnulus r) := by
  obtain ⟨e, hs, ht, he, hei⟩ := h
  exact SurfaceBiholomorphicTo.of_full_coordinate (surfaceRoundAnnulus r) e hs ht he hei

/-- The intrinsic modulus used by the construction is bounded by the public model supremum. -/
theorem conformalAnnulusModulus_le_annulusModulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] :
    MCWDClassification.conformalAnnulusModulus M ≤ surfaceAnnulusModulus M := by
  classical
  by_cases h : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      MCWDClassification.HasConformalRoundAnnulusModel M r
  · obtain ⟨r, hr0, hr1, hr⟩ := h
    rw [MCWDClassification.conformalAnnulusModulus_eq_of_model r hr0 hr1 hr]
    have hm := biholomorphicTo_roundAnnulus_of_model hr
    unfold surfaceAnnulusModulus MCWDClassification.extendedRoundAnnulusModulus
    split_ifs with hz
    · subst r
      exact le_sSup (Or.inl ⟨rfl, Or.inr hm⟩)
    · apply le_sSup
      apply Or.inr
      refine ⟨r, lt_of_le_of_ne hr0 (Ne.symm hz), hr1, hm, ?_⟩
      simp only [MCWDClassification.roundAnnulusModulus]
  · unfold MCWDClassification.conformalAnnulusModulus
    rw [dite_eq_right h]
    exact bot_le

end MCWDClassificationPalomar

#print axioms MCWDClassificationPalomar.SurfaceBiholomorphicTo.of_full_coordinate
#print axioms MCWDClassificationPalomar.biholomorphicTo_roundAnnulus_of_model
#print axioms MCWDClassificationPalomar.conformalAnnulusModulus_le_annulusModulus
