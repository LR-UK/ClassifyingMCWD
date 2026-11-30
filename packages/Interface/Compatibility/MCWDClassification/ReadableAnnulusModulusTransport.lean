module
public import DefinitionSections.SurfaceConformalModels
public import DefinitionSections.Section01

@[expose] public section
noncomputable section
open Set Function TopologicalSpace
open scoped Manifold
namespace MCWDClassificationPalomar

/-- A global holomorphic homeomorphism transports every conformal model.
This is the model-level bridge for the readable modulus definition. -/
theorem SurfaceBiholomorphicTo.transport {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    (e : M ≃ₜ N) (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hei : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
    (V : Opens ℂ) (hM : SurfaceBiholomorphicTo M V) : SurfaceBiholomorphicTo N V := by
  obtain ⟨g,hg,hgi⟩ := hM
  exact ⟨e.symm.trans g, hg.comp hei, he.comp hgi⟩

/-- The set of possible model moduli is preserved by conformal transport;
this directly replaces the earlier nested-supremum transport proof. -/
theorem annulusModulus_le_of_holomorphic_homeomorph {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    (e : M ≃ₜ N) (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hei : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) :
    surfaceAnnulusModulus M ≤ surfaceAnnulusModulus N := by
  unfold surfaceAnnulusModulus
  apply sSup_le_sSup
  intro m hm
  rcases hm with ⟨ht,hmodel⟩ | ⟨r,hr0,hr1,hmodel,hvalue⟩
  · refine Or.inl ⟨ht,?_⟩
    exact hmodel.imp (SurfaceBiholomorphicTo.transport e he hei surfacePuncturedPlane)
      (SurfaceBiholomorphicTo.transport e he hei (surfaceRoundAnnulus 0))
  · exact Or.inr ⟨r,hr0,hr1,SurfaceBiholomorphicTo.transport e he hei (surfaceRoundAnnulus r) hmodel,hvalue⟩

/-- The readable conformal modulus is invariant under a global holomorphic
homeomorphism with holomorphic inverse. -/
theorem annulusModulus_eq_of_holomorphic_homeomorph {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    (e : M ≃ₜ N) (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hei : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) :
    surfaceAnnulusModulus M = surfaceAnnulusModulus N :=
  le_antisymm (annulusModulus_le_of_holomorphic_homeomorph e he hei)
    (annulusModulus_le_of_holomorphic_homeomorph e.symm hei he)

#print axioms SurfaceBiholomorphicTo.transport
#print axioms annulusModulus_le_of_holomorphic_homeomorph
#print axioms annulusModulus_eq_of_holomorphic_homeomorph
end MCWDClassificationPalomar
