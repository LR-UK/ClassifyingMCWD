module
/- Selected pinned source qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original namespace and proof bodies are retained; module/public exposure and import paths are adapted.
Original attribution/licensing is retained below. -/
public import MCWDClassification.CanonicalOrientation.Topology.Homology.SimplexBoundary

@[expose] public section


/-! # Explicit augmentation of the original integral singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Sum of the actual integer coefficients in degree zero. -/
def integralSingularAugmentation : (integralSingularChains X).X 0 →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis 0 X).constr (M' := ℤ) ℕ (fun _ => 1)

/-- Every original coefficient-one vertex has augmentation one. -/
theorem integralSingularAugmentation_simplex (σ : integralSingularSimplex 0 X) :
    integralSingularAugmentation (integralSimplexChain 0 σ) = 1 := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 X).constr_basis ℕ _ σ

/-- The actual boundary has zero augmentation in degree zero. -/
theorem integralSingularAugmentation_boundary :
    integralSingularAugmentation.comp ((integralSingularChains X).d 1 0).hom = 0 := by
  apply (integralSingularChainBasis 1 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change integralSingularAugmentation ((integralSingularChains X).d 1 0
    (integralSimplexChain 1 σ)) = 0
  rw [integralSimplexChain_boundary_one, map_sub,
    integralSingularAugmentation_simplex, integralSingularAugmentation_simplex, sub_self]

end DifferentialGeometry.Topology
