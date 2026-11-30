module
public import DefinitionSections.Section01

/-! Intrinsic conformal models for arbitrary Riemann surfaces.
The plane-set interface uses ordinary functions; its proved comparison with
these intrinsic models belongs to the implementation. -/
@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal
namespace MCWDClassificationPalomar
/-- The punctured complex plane, with its open-domain topology. -/
def surfacePuncturedPlane : Opens ℂ :=
  ⟨({0} : Set ℂ)ᶜ, isClosed_singleton.isOpen_compl⟩

/-- The round annulus r < |z| < 1. At r = 0 this is the punctured unit disc. -/
def surfaceRoundAnnulus (r : ℝ) : Opens ℂ :=
  ⟨{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

/-- A conformal isomorphism onto an open plane domain: a global homeomorphism
with complex differentiability in both directions. -/
def SurfaceBiholomorphicTo (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    (V : Opens ℂ) : Prop :=
  ∃ e : M ≃ₜ V,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm

/-- Conformal modulus, as the supremum of the values of its conformal models.
Punctured planes and punctured discs give ∞; a round annulus r < |z| < 1
gives log(1/r)/(2π). The value is zero when there is no such model. -/
def surfaceAnnulusModulus (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] : ℝ≥0∞ :=
  sSup {m : ℝ≥0∞ |
    (m = ⊤ ∧ (SurfaceBiholomorphicTo M surfacePuncturedPlane ∨
      SurfaceBiholomorphicTo M (surfaceRoundAnnulus 0))) ∨
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ SurfaceBiholomorphicTo M (surfaceRoundAnnulus r) ∧
      m = ENNReal.ofReal (Real.log (1/r) / (2*Real.pi))}


end MCWDClassificationPalomar
