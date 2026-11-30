module
public import MCWDClassification.DiscAutomorphismTopology
public import MCWDClassification.DiscRotations
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

@[expose] public section
open Set Function Metric
open scoped Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The standard fractional-linear form, transferred from the existing TauCeti
classification to the disc model used for the surface coverings. -/
theorem discAut_standard_form (e : DiscAut) :
    ∃ u : Circle, ∀ z : unitDisc,
      (e.val z : ℂ) = (u : ℂ) *
        (((z : ℂ) - (e.val.symm discZero : ℂ)) /
          (1 - conj (e.val.symm discZero : ℂ) * (z : ℂ))) := by
  let f : ℂ → ℂ := planeExtension (fun z => (e.val z : ℂ))
  let g : ℂ → ℂ := planeExtension (fun z => (e.val.symm z : ℂ))
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp e.property.1)
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp e.property.2)
  have hfv (z : unitDisc) : f z = (e.val z : ℂ) := planeExtension_coe _ z
  have hgv (z : unitDisc) : g z = (e.val.symm z : ℂ) := planeExtension_coe _ z
  have hfm : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [show f z = (e.val ⟨z, hz⟩ : ℂ) from hfv ⟨z, hz⟩]
    exact (e.val ⟨z, hz⟩).property
  have hgm : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [show g z = (e.val.symm ⟨z, hz⟩ : ℂ) from hgv ⟨z, hz⟩]
    exact (e.val.symm ⟨z, hz⟩).property
  have hgf : LeftInvOn g f (ball (0 : ℂ) 1) := by
    intro z hz
    rw [show f z = (e.val ⟨z, hz⟩ : ℂ) from hfv ⟨z, hz⟩, hgv]
    simp
  have hfg : RightInvOn g f (ball (0 : ℂ) 1) := by
    intro z hz
    rw [show g z = (e.val.symm ⟨z, hz⟩ : ℂ) from hgv ⟨z, hz⟩, hfv]
    simp
  obtain ⟨u, a, ha, hform⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv hf hg hfm hgm hgf hfg
  refine ⟨u, fun z => ?_⟩
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.property
  let Z : Complex.UnitDisc := Complex.UnitDisc.mk (z : ℂ) hz
  have h := hform Z
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, ha] at h
  change f z = (u : ℂ) * (((z : ℂ) - g 0) / (1 - conj (g 0) * (z : ℂ))) at h
  simpa only [hfv, show g 0 = (e.val.symm discZero : ℂ) from hgv discZero] using h

end MCWDClassification

