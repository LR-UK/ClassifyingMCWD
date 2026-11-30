module
public import DefinitionSections.SurfaceConformalModels
public import MCWDClassification.GeometryCompatibility
public import BoundedWanderingDomains.Surfaces.SubtypeHolomorphic

/-! # Conformal models of open plane domains

The ordinary-function definition and the intrinsic surface definition of
conformal equivalence give the same conformal modulus. -/

@[expose] public section
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ENNReal
namespace MCWDClassificationPalomar.Implementation
open AreaDeficit.Surfaces

/-- Ambient mutually inverse holomorphic maps describe the intrinsic conformal
isomorphism between the corresponding open plane domains. -/
theorem planeBiholomorphicTo_iff_surface (U V : Opens ℂ) :
    BiholomorphicTo (U : Set ℂ) (V : Set ℂ) ↔ SurfaceBiholomorphicTo U V := by
  constructor
  · rintro ⟨_, _, p, q, hp, hq, hpd, hqd, hqp, hpq⟩
    let e : U ≃ₜ V :=
      { toEquiv :=
          { toFun := fun z => ⟨p z, hp z.property⟩
            invFun := fun z => ⟨q z, hq z.property⟩
            left_inv := fun z => Subtype.ext (hqp z z.property)
            right_inv := fun z => Subtype.ext (hpq z z.property) }
        continuous_toFun := hpd.continuousOn.domRestrict.subtype_mk _
        continuous_invFun := hqd.continuousOn.domRestrict.subtype_mk _ }
    refine ⟨e, ?_, ?_⟩
    · apply (mdifferentiable_subtypeVal_comp_iff V _).mp
      intro z
      change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : U => p x) z
      apply mdifferentiableAt_subtype_iff.mpr
      exact ((hpd z z.property).differentiableAt
        (U.isOpen.mem_nhds z.property)).mdifferentiableAt
    · apply (mdifferentiable_subtypeVal_comp_iff U _).mp
      intro z
      change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : V => q x) z
      apply mdifferentiableAt_subtype_iff.mpr
      exact ((hqd z z.property).differentiableAt
        (V.isOpen.mem_nhds z.property)).mdifferentiableAt
  · rintro ⟨e, he, hi⟩
    let p : ℂ → ℂ := planeExtension (fun z : U => (e z : ℂ))
    let q : ℂ → ℂ := planeExtension (fun z : V => (e.symm z : ℂ))
    have hp (z : U) : p z = (e z : ℂ) := planeExtension_coe _ _
    have hq (z : V) : q z = (e.symm z : ℂ) := planeExtension_coe _ _
    refine ⟨U.isOpen, V.isOpen, p, q, ?_, ?_,
      planeExtension_differentiableOn ((mdifferentiable_subtype_val V).comp he),
      planeExtension_differentiableOn ((mdifferentiable_subtype_val U).comp hi),
      ?_, ?_⟩
    · intro z hz
      exact (hp ⟨z, hz⟩).symm ▸ (e ⟨z, hz⟩).property
    · intro z hz
      exact (hq ⟨z, hz⟩).symm ▸ (e.symm ⟨z, hz⟩).property
    · intro z hz
      rw [show p z = (e ⟨z, hz⟩ : ℂ) from hp ⟨z, hz⟩, hq]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
    · intro z hz
      rw [show q z = (e.symm ⟨z, hz⟩ : ℂ) from hq ⟨z, hz⟩, hp]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)

/-- The ambient-set and intrinsic-surface moduli agree on open plane domains. -/
theorem planeAnnulusModulus_eq_surface (U : Opens ℂ) :
    annulusModulus (U : Set ℂ) = surfaceAnnulusModulus U := by
  have hP : BiholomorphicTo (U : Set ℂ) puncturedPlane ↔
      SurfaceBiholomorphicTo U surfacePuncturedPlane :=
    planeBiholomorphicTo_iff_surface U surfacePuncturedPlane
  have hA (r : ℝ) : BiholomorphicTo (U : Set ℂ) (roundAnnulus r) ↔
      SurfaceBiholomorphicTo U (surfaceRoundAnnulus r) :=
    planeBiholomorphicTo_iff_surface U (surfaceRoundAnnulus r)
  unfold annulusModulus surfaceAnnulusModulus
  simp only [hP, hA]

end MCWDClassificationPalomar.Implementation
