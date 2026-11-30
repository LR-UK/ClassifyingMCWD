module
public import MCWDClassification.TranslationCoordinates
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section
open Set Metric Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Extract a holomorphic disc coordinate from the actual analytic conjugacy
in Theorem 2.9. Holomorphicity is proved from the analytic plane map and the
open-subset inclusion; it is not added as a new coordinate hypothesis. -/
theorem exists_holomorphic_translation_coordinate (H : ClosedSubgroup DiscAut)
    (Ω : Set ℂ) (h : ConformallyConjugateToTranslations H Ω) :
    ∃ φ : C(unitDisc, ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧
      (∀ x, φ x ∈ Ω) ∧
      (∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, ht, hfull⟩ := h
  let c : C(unitDisc, ℂ) := ⟨fun z => φ z,
    hφ.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)⟩
  refine ⟨c, ?_, (fun x => hmφ x.property), ?_⟩
  · intro x
    exact (hφ x x.property).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiable_subtype_val unitDisc x)
  · intro γ
    exact ht γ.val γ.property

end MCWDClassification
