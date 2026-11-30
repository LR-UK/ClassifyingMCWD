module
public import MCWDClassification.CyclicCoverCoordinates
public import MCWDClassification.TranslationCoordinates

@[expose] public section
open Set Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Reversing the sign of a period leaves integer-translation equivalence unchanged. -/
theorem int_translation_neg_iff (t : ℝ) (a b : ℂ) :
    (∃ n : ℤ, b = a + ((n • (-t) : ℝ) : ℂ)) ↔
      ∃ n : ℤ, b = a + ((n • t : ℝ) : ℂ) := by
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨-n, ?_⟩ <;>
    simpa only [neg_smul, smul_neg, neg_neg] using hn

/-- A nontrivial cyclic deck group inside a translation group supplies an
actual coordinate homeomorphism and a positive period for its covering fibres. -/
theorem exists_positive_cover_coordinate
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    [IsCyclic (discDeckGroup p)] [Nontrivial (discDeckGroup p)]
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (hKH : discDeckGroup p ≤ H.toSubgroup) :
    ∃ E : unitDisc ≃ₜ Ω, ∃ t : ℝ, 0 < t ∧ ∀ a b : unitDisc,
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
  refine ⟨E, ?_⟩
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · refine ⟨-t, neg_pos.mpr hneg, fun a b => ?_⟩
    change p.projection a = p.projection b ↔
      ∃ n : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((n • (-t) : ℝ) : ℂ)
    rw [int_translation_neg_iff]
    exact hperiod a b
  · exact ⟨t, hpos, hperiod⟩

end MCWDClassification
