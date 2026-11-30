module
public import MCWDClassification.FuchsianGroups
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The upper half-plane model appearing in Theorem 2.9. -/
def translationHalfPlane : Set ℂ := {z | 0 < z.im}

/-- A horizontal bi-infinite strip; its height is required positive in 2.9. -/
def translationStrip (height : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < height}

/-- Conformal conjugacy with the full real-translation group on a plane domain.
The total plane functions are used only on their stated open domains. Analytic
inverse maps and both inclusions of the conjugated group are explicit. -/
def ConformallyConjugateToTranslations (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) : Prop :=
  ∃ φ ψ : ℂ → ℂ,
    AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ ψ Ω ∧
    MapsTo φ (ball (0 : ℂ) 1) Ω ∧ MapsTo ψ Ω (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z) ∧
    (∀ z ∈ Ω, φ (ψ z) = z) ∧
    (∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc, φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ ∈ H, ∀ z : unitDisc, φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))

end MCWDClassification
