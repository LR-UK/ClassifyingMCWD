module
public import MCWDClassification.Prop52NormalizedRadialEmbedding
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.Prop52NormalizedPlaneData
variable {F : HyperbolicSystem} {z : F.U 0}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D)

/-- The actual normalized annular plane embedding has its usual open image
coordinate, obtained from its proved holomorphy and injectivity. -/
def normalizedRadialChart (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (hea : e a ≠ 0)
    (heInv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    OpenPartialHomeomorph ℂ ℂ :=
  (N.normalizedRadialEmbedding_differentiableOn n B e a heInv).toOpenPartialHomeomorph
    (normalizedRadialDomain n B e a).isOpen
    (N.normalizedRadialEmbedding_injective n B e a hea)

theorem normalizedRadialChart_source (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (hea : e a ≠ 0)
    (heInv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    (N.normalizedRadialChart n B e a hea heInv).source = normalizedRadialDomain n B e a := by
  simp only [normalizedRadialChart, DifferentiableOn.toOpenPartialHomeomorph_source]

theorem normalizedRadialChart_apply (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (hea : e a ≠ 0)
    (heInv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    (N.normalizedRadialChart n B e a hea heInv : ℂ → ℂ) =
      N.normalizedRadialEmbedding n B e a := by
  simp only [normalizedRadialChart, DifferentiableOn.toOpenPartialHomeomorph_coe]
end MCWDClassification.Prop52NormalizedPlaneData
