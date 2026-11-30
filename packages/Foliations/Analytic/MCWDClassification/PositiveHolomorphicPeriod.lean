module
public import MCWDClassification.PositiveTranslationPeriod
public import MCWDClassification.HolomorphicTranslationCoordinates

@[expose] public section
open Set Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Retain holomorphicity in the positive-period covering coordinate; the
coordinate is built from the conformal translation conjugacy. -/
theorem exists_positive_holomorphic_cover_coordinate
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    [IsCyclic (discDeckGroup p)] [Nontrivial (discDeckGroup p)]
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (hKH : discDeckGroup p ≤ H.toSubgroup) :
    ∃ E : unitDisc ≃ₜ Ω,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc => (E z : ℂ)) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ a b : unitDisc,
        (p.projection a = p.projection b ↔
          ∃ n : ℤ, (E b : ℂ) = (E a : ℂ) + ((n • t : ℝ) : ℂ)) := by
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, ht, _⟩ := hH
  have hinj : Set.InjOn φ (ball (0 : ℂ) 1) := by
    intro a ha b hb he
    exact (hl a ha).symm.trans ((congrArg ψ he).trans (hl b hb))
  have hdeck : ∀ γ : discDeckGroup p, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val.val z : ℂ) = φ (z : ℂ) + (t : ℂ) :=
    fun γ => ht γ.val (hKH γ.property)
  obtain ⟨t, ht0, hperiod⟩ := exists_covering_translation_period p φ hinj hdeck
  let E := translationCoordinateHomeomorph Ω φ ψ hφ.continuousOn hψ.continuousOn hmφ hmψ hl hr
  refine ⟨E, ?_, ?_⟩
  · intro x
    exact (hφ x x.property).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiable_subtype_val unitDisc x)
  · rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · refine ⟨-t, neg_pos.mpr hneg, fun a b => ?_⟩
      change p.projection a = p.projection b ↔
        ∃ n : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((n • (-t) : ℝ) : ℂ)
      rw [int_translation_neg_iff]
      exact hperiod a b
    · exact ⟨t, hpos, hperiod⟩
end MCWDClassification
